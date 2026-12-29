module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Cross
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Invert about a distant pole and return the origin to the
origin. The radius and the positive conformal denominator are
uniformly controlled in a ball of half the pole distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex.Compression

open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (inversion)
open Stress.Geometry (radius_neg radius_sq radius_pos reflection_apply)
open Matrix

def transform (x y : Point 2) := (radius x ^ 2) • inversion (y-x) + x

def factor (x y : Point 2) : ℝ := radius (y-x)^2 / radius x ^ 2

variable {x y : Point 2}

private theorem square_sub (x y : Point 2) :
    radius (y-x)^2 = radius x ^ 2 - 2 * (x ⬝ᵥ y) + radius y^2 := by
  rw [radius_sq,radius_sq,radius_sq,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    dotProduct_comm y x]
  ring

theorem radius_eq (hx : x ≠ 0) (hy : y ≠ x) :
    radius (transform x y) = radius x * radius y / radius (y-x) := by
  have hd := radius_pos (sub_ne_zero.mpr hy)
  apply (sq_eq_sq₀ (show 0 ≤ radius _ from Real.sqrt_nonneg _)
    (div_nonneg (mul_nonneg (radius_pos hx).le
      (show 0 ≤ radius y from Real.sqrt_nonneg _)) hd.le)).mp
  rw [transform,inversion,smul_smul,radius_sq,add_dotProduct,dotProduct_add,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul,← radius_sq,div_pow,mul_pow (radius x) (radius y)]
  rw [sub_dotProduct,dotProduct_sub,dotProduct_comm y x,← radius_sq,square_sub]
  have hk : radius x ^ 2 - 2 * (x ⬝ᵥ y) + radius y^2 ≠ 0 := by
    rw [← square_sub]
    exact (sq_pos_of_pos hd).ne'
  field_simp
  ring

theorem factor_eq (hx : x ≠ 0) (y : Point 2) :
    factor x y = 1 - 2 * (x ⬝ᵥ y) / radius x ^ 2 + radius y^2 / radius x^2 := by
  rw [factor,square_sub,add_div,sub_div,div_self (pow_ne_zero 2 (radius_pos hx).ne')]

theorem form (hx : x ≠ 0) (hy : y ≠ x) :
    transform x y = (factor x y)⁻¹ • ((Stress.reflection x).mulVec y +
      (radius y ^ 2 / radius x ^ 2) • x) := by
  have hr := (radius_pos hx).ne'
  have hd := (radius_pos (sub_ne_zero.mpr hy)).ne'
  rw [transform,inversion,reflection_apply,factor]
  funext i
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
  field_simp
  linear_combination x i * square_sub x y

private theorem distance_bounds (h : 2 * radius y < radius x) :
    radius x / 2 < radius (y - x) ∧ radius (y - x) < 2 * radius x := by
  have hl : radius (x-0) ≤ radius (y-x) + radius (y-0) :=
    Current.Lattice.Unique.radius_triangle x 0 y
  have hu : radius (y-x) ≤ radius (0-y) + radius (0-x) :=
    Current.Lattice.Unique.radius_triangle y x 0
  rw [sub_zero,sub_zero] at hl
  rw [zero_sub,zero_sub,radius_neg,radius_neg] at hu
  have hy : 0 ≤ radius y := Real.sqrt_nonneg _
  constructor <;> linarith only [h,hl,hu,hy]

theorem radius_bound (h : 2 * radius y < radius x) :
    radius (transform x y) ≤ 2 * radius y := by
  have hy : 0 ≤ radius y := Real.sqrt_nonneg _
  have hx : x ≠ 0 := fun he => by rw [he,show radius (0 : Point 2) = 0 by simp [radius]] at h; linarith
  have hd : y ≠ x := fun he => by rw [← he] at h; linarith
  have hd' := (distance_bounds h).1
  rw [radius_eq hx hd,div_le_iff₀ (radius_pos (sub_ne_zero.mpr hd)),mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by linarith only [hd']) hy

theorem factor_bound (h : 2 * radius y < radius x) :
    factor x y ∈ Set.Icc (1/4:ℝ) 4 := by
  have hy : 0 ≤ radius y := Real.sqrt_nonneg _
  have hx : 0 < radius x := by linarith only [h,hy]
  obtain ⟨hl,hu⟩ := distance_bounds h
  rw [factor,Set.mem_Icc,le_div_iff₀ (sq_pos_of_pos hx),div_le_iff₀ (sq_pos_of_pos hx)]
  constructor
  · linarith only [pow_le_pow_left₀ (half_pos hx).le hl.le 2]
  linarith only [pow_le_pow_left₀ (show 0 ≤ radius (y-x) from Real.sqrt_nonneg _) hu.le 2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex.Compression
end
