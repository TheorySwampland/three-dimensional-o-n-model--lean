module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Turn.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import UniqueCFT.Field.TwoPointGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The spherical reflection is an involution, exchanges the origin
with any prescribed nonzero point for a suitable center, and preserves
the stereographic chord and conformal density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open QFTInfra.Foundation QFTInfra.CFT Real
open Stress.Geometry (radius_pos radius_smul radius_neg radius_sq)

variable {a x y : Point 2}

theorem turn_affine (a x : Point 2) : turn a x = factor a x • (x-a) + a := by
  rw [turn, inversion, factor, div_eq_mul_inv, smul_smul]

theorem factor_pos (hx : x ≠ a) : 0 < factor a x :=
  div_pos (by positivity) (sq_pos_of_pos (radius_pos (sub_ne_zero.mpr hx)))

private theorem turn_sub (a x : Point 2) : turn a x - a = factor a x • (x-a) := by
  rw [turn_affine, add_sub_cancel_right]

theorem turn_ne (hx : x ≠ a) : turn a x ≠ a := by
  intro h
  have he : turn a x - a = 0 := sub_eq_zero.mpr h
  rw [turn_sub] at he
  exact smul_ne_zero (factor_pos hx).ne' (sub_ne_zero.mpr hx) he

theorem factor_turn (hx : x ≠ a) : factor a (turn a x) = (factor a x)⁻¹ := by
  have hr := (radius_pos (sub_ne_zero.mpr hx)).ne'
  have hc : (4 + radius a^2) ≠ 0 := (show 0 < 4 + radius a^2 by positivity).ne'
  rw [factor, turn_sub, radius_smul (factor_pos hx).le, factor]
  field_simp [hr,hc]

theorem turn_twice (a x : Point 2) : turn a (turn a x) = x := by
  by_cases hx : x = a
  · have ha : turn a a = a := by rw [turn_affine]; simp
    rw [hx,ha,ha]
  · rw [turn_affine a (turn a x), factor_turn hx, turn_sub, smul_smul,
      inv_mul_cancel₀ (factor_pos hx).ne', one_smul, sub_add_cancel]

private theorem turn_zero (ha : a ≠ 0) : turn a 0 = (-4 / radius a^2) • a := by
  have hr := (radius_pos ha).ne'
  have he : -factor a 0 + 1 = -4 / radius a^2 := by
    rw [factor, zero_sub, radius_neg]
    field_simp [hr]
    ring
  calc
    turn a 0 = (-factor a 0 + 1) • a := by
      rw [turn_affine, zero_sub, add_smul, one_smul, neg_smul, smul_neg]
    _ = _ := by rw [he]

theorem turn_origin (hx : x ≠ 0) : ∃ a : Point 2, a ≠ 0 ∧ turn a 0 = x := by
  let a := -(4 / radius x^2) • x
  have hr := radius_pos hx
  have hc : 0 < 4 / radius x^2 := div_pos (by norm_num) (sq_pos_of_pos hr)
  have ha : a ≠ 0 := smul_ne_zero (neg_ne_zero.mpr hc.ne') hx
  have hrad : radius a^2 = (4 / radius x^2)^2 * radius x^2 := by
    dsimp only [a]
    rw [neg_smul, radius_neg, radius_smul hc.le, mul_pow]
  refine ⟨a,ha,?_⟩
  rw [turn_zero ha, hrad]
  change (-4 / ((4 / radius x^2)^2 * radius x^2)) • (-(4 / radius x^2) • x) = x
  rw [smul_smul, show -4 / ((4 / radius x^2)^2 * radius x^2) * -(4 / radius x^2) = 1 by
    field_simp [hr.ne'], one_smul]

private theorem radius_add_scaled (t : ℝ) (u v : Point 2) :
    radius (t • u + v)^2 = t^2 * radius u^2 + 2*t*(u ⬝ᵥ v) + radius v^2 := by
  simp only [radius_sq, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm v u]
  ring

private theorem density_factor (hx : x ≠ a) :
    1 + radius (turn a x)^2/4 = factor a x * (1 + radius x^2/4) := by
  have hr := (radius_pos (sub_ne_zero.mpr hx)).ne'
  have he := radius_add_scaled 1 (x-a) a
  rw [one_smul, sub_add_cancel] at he
  rw [turn_affine, radius_add_scaled, he, factor]
  field_simp [hr]
  ring

theorem weight_turn (d : ℝ) (hx : x ≠ a) :
    weight d (turn a x) * factor a x^d = weight d x := by
  change (1 + radius (turn a x)^2/4)^(-d) * factor a x^d = (1 + radius x^2/4)^(-d)
  rw [density_factor hx, Real.mul_rpow (factor_pos hx).le (by positivity),
    mul_right_comm, ← Real.rpow_add (factor_pos hx), neg_add_cancel, Real.rpow_zero, one_mul]

private theorem radius_difference (hx : x ≠ a) (hy : y ≠ a) :
    radius (turn a x - turn a y)^2 = factor a x * factor a y * radius (x-y)^2 := by
  have hx' := sub_ne_zero.mpr hx
  have hy' := sub_ne_zero.mpr hy
  have he : turn a x - turn a y =
      (4 + radius a^2) • (inversion (x-a) - inversion (y-a)) := by
    rw [turn, turn, add_sub_add_right_eq_sub, smul_sub]
  have hi : radius (inversion (x-a) - inversion (y-a)) =
      radius ((x-a)-(y-a)) / (radius (x-a)*radius (y-a)) :=
    UniqueCFT.radius_sub_inversion hx' hy'
  rw [he, radius_smul (by positivity), hi, sub_sub_sub_cancel_right, factor, factor]
  field_simp [(radius_pos hx').ne', (radius_pos hy').ne']

theorem chord_turn (hx : x ≠ a) (hy : y ≠ a) :
    chord (turn a x) (turn a y) = chord x y := by
  rw [chord, chord, radius_difference hx hy, density_factor hx, density_factor hy]
  have hp : 0 < 1 + radius x^2/4 := by positivity
  have hq : 0 < 1 + radius y^2/4 := by positivity
  field_simp [(factor_pos hx).ne', (factor_pos hy).ne', hp.ne', hq.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
