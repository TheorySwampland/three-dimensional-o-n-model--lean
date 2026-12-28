module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Direction
import UniqueCFT.Conformal.LowOrderInversion

/-! Exact geometry of a magnetic pair under inversion. Both endpoints
are expressed about their actual Euclidean midpoint, with the common
positive half-width obtained from the chord formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

variable {x u : Point 2} {h : ℝ}

/-- Product of the two distances to the inversion pole. -/
def product (x u : Point 2) (h : ℝ) : ℝ :=
  radius (x + h • u) * radius (x - h • u)

/-- The midpoint after inversion. -/
def center (x u : Point 2) (h : ℝ) : Point 2 :=
  (product x u h ^ 2)⁻¹ •
    ((radius x ^ 2 + h ^ 2) • x - (2 * h ^ 2 * (x ⬝ᵥ u)) • u)

/-- The normalized direction of the chord after inversion. -/
def orient (x u : Point 2) (h : ℝ) : Point 2 :=
  (product x u h)⁻¹ • secant x u h

/-- The half-width after inversion. -/
def width (x u : Point 2) (h : ℝ) : ℝ := h / product x u h

theorem product_pos (hp : x + h • u ≠ 0) (hm : x - h • u ≠ 0) :
    0 < product x u h :=
  mul_pos (radius_pos hp) (radius_pos hm)

theorem product_zero (x u : Point 2) : product x u 0 = radius x ^ 2 := by
  simp [product, pow_two]

theorem continuous_product (x u : Point 2) : Continuous (product x u) :=
  (continuous_radius.comp (by fun_prop : Continuous fun h : ℝ => x + h • u)).mul
    (continuous_radius.comp (by fun_prop : Continuous fun h : ℝ => x - h • u))

theorem eventually_ne (hx : x ≠ 0) (u : Point 2) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), x + h • u ≠ 0 ∧ x - h • u ≠ 0 := by
  have hp : Continuous fun h : ℝ => x + h • u := by fun_prop
  have hm : Continuous fun h : ℝ => x - h • u := by fun_prop
  have hp' : ∀ᶠ h in 𝓝 (0 : ℝ), x + h • u ≠ 0 :=
    (hp.continuousAt).eventually_ne (by simpa using hx)
  have hm' : ∀ᶠ h in 𝓝 (0 : ℝ), x - h • u ≠ 0 :=
    (hm.continuousAt).eventually_ne (by simpa using hx)
  exact (hp'.and hm').filter_mono nhdsWithin_le_nhds

theorem radius_plus_sq (x : Point 2) (hu : radius u = 1) (h : ℝ) :
    radius (x + h • u) ^ 2 = radius x ^ 2 + h ^ 2 + 2 * h * (x ⬝ᵥ u) := by
  have he : u ⬝ᵥ u = 1 := by rw [← radius_sq, hu, one_pow]
  simp only [radius_sq, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm u x, he]
  ring

theorem radius_minus_sq (x : Point 2) (hu : radius u = 1) (h : ℝ) :
    radius (x - h • u) ^ 2 = radius x ^ 2 + h ^ 2 - 2 * h * (x ⬝ᵥ u) := by
  rw [sub_eq_add_neg, ← neg_smul, radius_plus_sq x hu]
  ring

theorem product_sq (x : Point 2) (hu : radius u = 1) (h : ℝ) :
    product x u h ^ 2 = (radius x ^ 2 + h ^ 2) ^ 2 - (2 * h * (x ⬝ᵥ u)) ^ 2 := by
  rw [product, mul_pow, radius_plus_sq x hu, radius_minus_sq x hu]
  ring

theorem endpoint_plus (hu : radius u = 1)
    (hp : x + h • u ≠ 0) (hm : x - h • u ≠ 0) :
    inversion (x + h • u) = center x u h + width x u h • orient x u h := by
  have hp' := (radius_pos hp).ne'
  have hm' := (radius_pos hm).ne'
  funext i
  simp only [inversion, center, width, orient, product, secant, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  field_simp
  rw [radius_minus_sq x hu]
  ring

theorem endpoint_minus (hu : radius u = 1)
    (hp : x + h • u ≠ 0) (hm : x - h • u ≠ 0) :
    inversion (x - h • u) = center x u h - width x u h • orient x u h := by
  have hp' := (radius_pos hp).ne'
  have hm' := (radius_pos hm).ne'
  funext i
  simp only [inversion, center, width, orient, product, secant, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  field_simp
  rw [radius_plus_sq x hu]
  ring

theorem chord (x u : Point 2) (hh : 0 < h) :
    radius ((x + h • u) - (x - h • u)) = 2 * h * radius u := by
  rw [sub_eq_add_neg x (h • u), add_sub_add_left_eq_sub, radius_antipodal,
    radius_smul hh.le, mul_assoc]

theorem orient_unit (hu : radius u = 1) (hh : 0 < h)
    (hp : x + h • u ≠ 0) (hm : x - h • u ≠ 0) :
    radius (orient x u h) = 1 := by
  have hch : radius (inversion (x + h • u) - inversion (x - h • u)) =
      radius ((x + h • u) - (x - h • u)) / product x u h :=
    UniqueCFT.radius_sub_inversion hp hm
  have hw : 0 < width x u h := div_pos hh (product_pos hp hm)
  rw [endpoint_plus hu hp hm, endpoint_minus hu hp hm, chord _ _ hw, chord _ _ hh,
    hu, mul_one, mul_div_assoc] at hch
  exact (mul_left_cancel₀ (show 2 * width x u h ≠ 0 by positivity)
    (hch.trans (mul_one (2 * width x u h)).symm))

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
