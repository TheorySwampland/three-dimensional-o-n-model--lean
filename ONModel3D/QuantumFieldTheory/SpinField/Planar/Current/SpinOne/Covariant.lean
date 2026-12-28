module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Chart
public import UniqueCFT.Conformal.LowOrderInversion
public import UniqueCFT.Conformal.Kelvin.Test

/-!
# One vector and two scalars under conformal maps

The unique covariant expression is the difference of the two inverted
separations, contracted with the polarization. Its behavior under
inversion follows from one identity for successive inversions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open QFTInfra.Foundation QFTInfra.CFT Matrix
open Stress.Geometry hiding reflection_apply reflection_symm reflection_orthogonal
open scoped Topology

variable {Δ r : ℝ} {u v x y b : Point 2} {Q : Frame 2}

/-- Positions of the vector and of the two scalars, then the polarization. -/
abbrev Triple : Type := Point 2 → Point 2 → Point 2 → Point 2 → ℝ

/-- Three distinct positions. -/
structure Apart (u x y : Point 2) : Prop where
  left : u ≠ x
  right : u ≠ y
  outer : x ≠ y

/-- Covariance with dimension two for the vector and Δ for each scalar. -/
structure Covariant (Δ : ℝ) (F : Triple) : Prop where
  linear : ∀ {u x y}, Apart u x y → IsLinearMap ℝ (F u x y)
  similarity : ∀ {u x y}, Apart u x y → ∀ (v b : Point 2) (Q : Frame 2) (r : ℝ),
    Q.transpose * Q = 1 → 0 < r →
    F (r • Q.mulVec u + b) (r • Q.mulVec x + b) (r • Q.mulVec y + b) (Q.mulVec v) =
      r ^ (-(2 + 2 * Δ)) * F u x y v
  inversion : ∀ {u x y}, Apart u x y → u ≠ 0 → x ≠ 0 → y ≠ 0 → ∀ v : Point 2,
    F (inversion u) (inversion x) (inversion y) ((reflection u).mulVec v) =
      radius u ^ 4 * (radius x ^ (2 * Δ) * radius y ^ (2 * Δ)) * F u x y v

theorem reflect (u v : Point 2) :
    (reflection u).mulVec v = v - ((2 / radius u ^ 2) * (u ⬝ᵥ v)) • u :=
  Stress.Geometry.reflection_apply u v

theorem reflect_dot (hu : u ≠ 0) (v w : Point 2) :
    (reflection u).mulVec v ⬝ᵥ (reflection u).mulVec w = v ⬝ᵥ w := by
  have hr := pow_ne_zero 2 (radius_pos hu).ne'
  rw [radius_sq] at hr
  rw [reflect, reflect, radius_sq]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm v u]
  field_simp
  ring

theorem orthogonal_dot (hQ : Q.transpose * Q = 1) (v w : Point 2) :
    Q.mulVec v ⬝ᵥ Q.mulVec w = v ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ, one_mulVec]

theorem inversion_injective : Function.Injective (inversion (d := 2)) :=
  UniqueCFT.Kelvin.inv_bijective.1

theorem inversion_nonzero (hx : x ≠ 0) : inversion x ≠ 0 :=
  mt UniqueCFT.Kelvin.inv_eq_zero.mp hx

theorem inversion_twice (x : Point 2) : inversion (inversion x) = x :=
  UniqueCFT.Kelvin.inv_inv x

theorem inversion_neg (x : Point 2) : inversion (-x) = -inversion x := by
  rw [inversion, inversion, radius_neg, smul_neg]

theorem inversion_similar (hQ : Q.transpose * Q = 1) (hr : 0 < r) (x : Point 2) :
    inversion (r • Q.mulVec x) = r⁻¹ • Q.mulVec (inversion x) := by
  rw [inversion, inversion, radius_smul hr.le, radius_mulVec hQ, mulVec_smul, smul_smul,
    smul_smul]
  congr 1
  field_simp

theorem inversion_radius (hx : x ≠ 0) (hy : y ≠ 0) :
    radius (inversion x - inversion y) = radius (x - y) / (radius x * radius y) :=
  UniqueCFT.radius_sub_inversion hx hy

/-- Two successive inversions, around zero and around an image point. -/
theorem inversion_sub (hu : u ≠ 0) (hx : x ≠ 0) (h : u ≠ x) :
    inversion (inversion x - inversion u) =
      radius u ^ 2 • (reflection u).mulVec (inversion (x - u)) - u := by
  have hU := (radius_pos hu).ne'
  have hX := (radius_pos hx).ne'
  have hd := (radius_pos (sub_ne_zero.mpr h.symm)).ne'
  have he : radius (x - u) ^ 2 = radius x ^ 2 - 2 * (u ⬝ᵥ x) + radius u ^ 2 := by
    simp only [radius_sq, sub_dotProduct, dotProduct_sub, dotProduct_comm x u]
    ring
  have hs : u ⬝ᵥ (x - u) = u ⬝ᵥ x - radius u ^ 2 := by rw [dotProduct_sub, radius_sq]
  have h₁ : inversion (x - u) = (radius (x - u) ^ 2)⁻¹ • (x - u) := rfl
  have h₂ : inversion (inversion x - inversion u) =
      ((radius (x - u) / (radius x * radius u)) ^ 2)⁻¹ •
        ((radius x ^ 2)⁻¹ • x - (radius u ^ 2)⁻¹ • u) := by
    rw [← inversion_radius hx hu]
    rfl
  rw [reflect, h₁, h₂, dotProduct_smul, hs, smul_eq_mul]
  have hD : radius x ^ 2 - 2 * (u ⬝ᵥ x) + radius u ^ 2 ≠ 0 := he ▸ pow_ne_zero 2 hd
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_pow, mul_pow, he]
  field_simp
  ring

/-- Contraction of the polarization with the difference of the two
inverted separations. -/
def shape (Δ : ℝ) : Triple := fun u x y v =>
  v ⬝ᵥ (inversion (x - u) - inversion (y - u)) /
    (radius (x - y) ^ (2 * Δ - 1) * radius (x - u) * radius (y - u))

theorem shape_swap (Δ : ℝ) (u x y v : Point 2) : shape Δ u y x v = -shape Δ u x y v := by
  have hn : y - x = -(x - y) := by abel
  rw [shape, shape, hn, radius_neg, ← neg_div, ← dotProduct_neg, neg_sub, mul_right_comm]

private theorem shape_similarity (h : Apart u x y) (hQ : Q.transpose * Q = 1) (hr : 0 < r) :
    shape Δ (r • Q.mulVec u + b) (r • Q.mulVec x + b) (r • Q.mulVec y + b) (Q.mulVec v) =
      r ^ (-(2 + 2 * Δ)) * shape Δ u x y v := by
  have hd (p q : Point 2) :
      r • Q.mulVec p + b - (r • Q.mulVec q + b) = r • Q.mulVec (p - q) := by
    rw [add_sub_add_right_eq_sub, ← smul_sub, ← mulVec_sub]
  have h₁ := (radius_pos (sub_ne_zero.mpr h.left.symm)).ne'
  have h₂ := (radius_pos (sub_ne_zero.mpr h.right.symm)).ne'
  have h₃ := radius_pos (sub_ne_zero.mpr h.outer)
  have h₄ := (Real.rpow_pos_of_pos h₃ (2 * Δ - 1)).ne'
  have h₅ := (Real.rpow_pos_of_pos hr (2 * Δ)).ne'
  simp only [shape, hd, inversion_similar hQ hr, radius_smul hr.le, radius_mulVec hQ]
  rw [← smul_sub, ← mulVec_sub, dotProduct_smul, orthogonal_dot hQ, smul_eq_mul,
    Real.mul_rpow hr.le h₃.le, Real.rpow_neg hr.le, Real.rpow_add hr, Real.rpow_ofNat,
    Real.rpow_sub hr, Real.rpow_one]
  field_simp

private theorem shape_inversion (h : Apart u x y) (hu : u ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    shape Δ (inversion u) (inversion x) (inversion y) ((reflection u).mulVec v) =
      radius u ^ 4 * (radius x ^ (2 * Δ) * radius y ^ (2 * Δ)) * shape Δ u x y v := by
  have h₁ := (radius_pos (sub_ne_zero.mpr h.left.symm)).ne'
  have h₂ := (radius_pos (sub_ne_zero.mpr h.right.symm)).ne'
  have h₃ := radius_pos (sub_ne_zero.mpr h.outer)
  have h₄ := (Real.rpow_pos_of_pos h₃ (2 * Δ - 1)).ne'
  have hU := (radius_pos hu).ne'
  have hX := radius_pos hx
  have hY := radius_pos hy
  have h₅ := (Real.rpow_pos_of_pos hX (2 * Δ)).ne'
  have h₆ := (Real.rpow_pos_of_pos hY (2 * Δ)).ne'
  rw [shape, inversion_sub hu hx h.left, inversion_sub hu hy h.right, sub_sub_sub_cancel_right,
    ← smul_sub, ← mulVec_sub, dotProduct_smul, reflect_dot hu, inversion_radius hx hy,
    inversion_radius hx hu, inversion_radius hy hu, Real.div_rpow h₃.le (by positivity),
    Real.mul_rpow hX.le hY.le, Real.rpow_sub hX, Real.rpow_sub hY, Real.rpow_one, Real.rpow_one,
    smul_eq_mul, shape]
  field_simp

theorem shape_covariant (Δ : ℝ) : Covariant Δ (shape Δ) where
  linear _ := by
    refine ⟨fun v w => ?_, fun c v => ?_⟩
    · simp only [shape, add_dotProduct, add_div]
    · simp only [shape, smul_dotProduct, smul_eq_mul, mul_div_assoc]
  similarity h v b Q r hQ hr := shape_similarity h hQ hr
  inversion h hu hx hy v := shape_inversion h hu hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
