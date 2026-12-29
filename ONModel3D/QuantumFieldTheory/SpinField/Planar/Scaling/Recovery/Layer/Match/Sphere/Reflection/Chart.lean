module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Mirror.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Reflection.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A conformal chart from the unit ball to a half-space. Translate the
pole at minus the first unit vector to the origin, invert, and
translate back by one half. Inversion in the unit sphere becomes the
reflection of the first coordinate, including all scalar weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Reflection

open Critical
open QFTInfra.Foundation hiding radius
open Critical.Interaction (radius)
open Scaling.Collision.Mirror (point point_apply reflect reflect_apply)
open Stress.Multiple.Expansion.Window
  (placeTest placeTest_image placeTest_compact placeTest_support kelvin kelvin_acts)
open UniqueCFT.Kelvin (Good inv)

/-- The first unit vector. Its negative is the pole of the chart. -/
def axis : Point 2 := Pi.single 0 1

def one : Spacing := ⟨1, zero_lt_one⟩

def half : Point 2 := (1 / 2 : ℝ) • axis

def chart (Δ : ℝ) (f : RealTest) : RealTest :=
  placeTest Δ one (-half) (kelvin Δ (placeTest Δ one axis f))

variable {Δ : ℝ} {f : RealTest}

theorem place_apply (Δ : ℝ) (x : Point 2) (f : RealTest) (y : Point 2) :
    placeTest Δ one x f y = f (y - x) := by
  have h := placeTest_image Δ one x f (y - x)
  rwa [show one.val = 1 from rfl, one_smul, sub_add_cancel, Real.one_rpow, one_mul] at h

theorem radius_sq (x : Point 2) : radius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [radius, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_three]

theorem radius_nonneg (x : Point 2) : 0 ≤ radius x := Real.sqrt_nonneg _

theorem radius_sq_pos {x : Point 2} (hx : x ≠ 0) : 0 < radius x ^ 2 := by
  refine (sq_nonneg _).lt_of_ne fun h => hx ?_
  rw [radius_sq] at h
  funext i
  fin_cases i
  · exact pow_eq_zero_iff two_ne_zero |>.mp
      (by linarith only [h, sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)] : x 0 ^ 2 = 0)
  · exact pow_eq_zero_iff two_ne_zero |>.mp
      (by linarith only [h, sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)] : x 1 ^ 2 = 0)
  · exact pow_eq_zero_iff two_ne_zero |>.mp
      (by linarith only [h, sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)] : x 2 ^ 2 = 0)

theorem inv_apply (x : Point 2) (i : Fin 3) : inv x i = (radius x ^ 2)⁻¹ * x i := rfl

theorem radius_axis : radius (-axis) = 1 := by
  rw [← sq_eq_sq₀ (radius_nonneg _) zero_le_one, radius_sq]
  simp [axis]

theorem inv_axis : inv (-axis) = -axis := by
  funext i
  rw [inv_apply, radius_axis, one_pow, inv_one, one_mul]

/-- The chart needs only that the window avoids its pole. -/
theorem shifted_good (Δ : ℝ) (hf : HasCompactSupport ⇑f) (hp : -axis ∉ tsupport ⇑f) :
    Good (placeTest Δ one axis f) := by
  refine ⟨placeTest_compact Δ one axis hf, fun h => ?_⟩
  obtain ⟨v, hv, he⟩ := placeTest_support Δ one axis hf h
  have he' : v = -axis := eq_neg_of_add_eq_zero_left ((congrArg (· + axis) (one_smul ℝ v)).symm.trans he)
  exact hp (he' ▸ hv)

theorem chart_apply (hf : HasCompactSupport ⇑f) (hp : -axis ∉ tsupport ⇑f) (y : Point 2) :
    chart Δ f y = radius (y + half) ^ (2 * Δ - 6) * f (inv (y + half) - axis) := by
  rw [chart, place_apply, sub_neg_eq_add, kelvin_acts Δ _ (shifted_good Δ hf hp), place_apply]

/-- Distance to the pole in the inverted coordinate. -/
theorem radius_shift {u : Point 2} (hu : u ≠ 0) :
    radius (inv u - axis) ^ 2 = (radius u ^ 2)⁻¹ * (1 - 2 * u 0 + radius u ^ 2) := by
  have h := (radius_sq_pos hu).ne'
  rw [radius_sq (inv u - axis)]
  simp only [Pi.sub_apply, inv_apply, axis, Pi.single_eq_same,
    Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide),
    Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide), sub_zero]
  have hq := radius_sq u
  generalize radius u ^ 2 = U at h hq ⊢
  field_simp
  linear_combination (-1 : ℝ) * hq

theorem chart_ahead (hf : HasCompactSupport ⇑f) (hr : ∀ x ∈ tsupport ⇑f, radius x < 1) :
    Ahead (chart Δ f) := by
  have hp : -axis ∉ tsupport ⇑f := fun h => (hr _ h).ne radius_axis
  refine ⟨placeTest_compact Δ one _ ((kelvin_acts Δ).good (shifted_good Δ hf hp)).1, fun y hy => ?_⟩
  rw [chart_apply hf hp] at hy
  have hx := subset_tsupport _ (Function.mem_support.mpr (right_ne_zero_of_mul hy))
  have hu : y + half ≠ 0 := fun h => by
    rw [h, UniqueCFT.Kelvin.inv_zero, zero_sub] at hx
    exact hp hx
  have h := pow_lt_one₀ (radius_nonneg _) (hr _ hx) two_ne_zero
  rw [radius_shift hu, inv_mul_lt_iff₀ (radius_sq_pos hu), mul_one] at h
  have h₀ : (y + half) 0 = y 0 + 1 / 2 := by simp [half, axis]
  rw [h₀] at h
  linarith only [h]

private theorem mirror_zero (y : Point 2) : (point 0 y + half) 0 = 1 - (y + half) 0 := by
  simp only [Pi.add_apply, point_apply, half, axis, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
    ite_true]
  ring

private theorem mirror_other (y : Point 2) {i : Fin 3} (hi : i ≠ 0) :
    (point 0 y + half) i = (y + half) i := by
  rw [Pi.add_apply, point_apply, ite_eq_right hi, Pi.add_apply]

private theorem mirror_radius (y : Point 2) :
    radius (point 0 y + half) ^ 2 = 1 - 2 * (y + half) 0 + radius (y + half) ^ 2 := by
  rw [radius_sq, radius_sq, mirror_zero, mirror_other y (by decide), mirror_other y (by decide)]
  ring

/-- Unit inversion is conjugate to reflection of the first coordinate. -/
private theorem mirror_inv {y : Point 2} (hu : y + half ≠ 0) (hv : point 0 y + half ≠ 0) :
    inv (inv (y + half) - axis) = inv (point 0 y + half) - axis := by
  have h₁ := (radius_sq_pos hu).ne'
  have h₂ := (radius_sq_pos hv).ne'
  have hm := mirror_radius y
  funext i
  rw [inv_apply, radius_shift hu, ← hm, Pi.sub_apply, Pi.sub_apply, inv_apply, inv_apply]
  generalize radius (point 0 y + half) ^ 2 = V at h₂ hm ⊢
  generalize radius (y + half) ^ 2 = U at h₁ hm ⊢
  by_cases hi : i = 0
  · subst i
    rw [mirror_zero, show axis 0 = 1 from Pi.single_eq_same _ _]
    field_simp
    linear_combination hm
  rw [mirror_other y hi, show axis i = 0 from Pi.single_eq_of_ne hi _, sub_zero, sub_zero]
  field_simp

private theorem mirror_length {y : Point 2} (hu : y + half ≠ 0) :
    radius (y + half) * radius (inv (y + half) - axis) = radius (point 0 y + half) := by
  rw [← sq_eq_sq₀ (mul_nonneg (radius_nonneg _) (radius_nonneg _)) (radius_nonneg _), mul_pow,
    radius_shift hu, mirror_radius, mul_inv_cancel_left₀ (radius_sq_pos hu).ne']

theorem kelvin_pole (hf : Good f) (hp : -axis ∉ tsupport ⇑f) :
    -axis ∉ tsupport ⇑(kelvin Δ f) := fun h => by
  obtain ⟨x, hx, he⟩ := (kelvin_acts Δ).support hf h
  have hx' : x = -axis := by rw [← UniqueCFT.Kelvin.inv_inv x, he, inv_axis]
  exact hp (hx' ▸ hx)

theorem chart_kelvin (hf : Good f) (hp : -axis ∉ tsupport ⇑f) :
    chart Δ (kelvin Δ f) = reflect 0 (chart Δ f) := by
  have hz {x : Point 2} (hx : x ∉ tsupport ⇑f) : f x = 0 := image_eq_zero_of_notMem_tsupport hx
  apply SchwartzMap.ext
  intro y
  rw [reflect_apply, chart_apply hf.1 hp,
    chart_apply ((kelvin_acts Δ).good hf).1 (kelvin_pole hf hp), kelvin_acts Δ f hf]
  by_cases hu : y + half = 0
  · have hv : point 0 y + half = axis := by
      funext i
      by_cases hi : i = 0
      · subst i
        rw [mirror_zero, hu, show axis 0 = 1 from Pi.single_eq_same _ _, Pi.zero_apply, sub_zero]
      rw [mirror_other y hi, hu, show axis i = 0 from Pi.single_eq_of_ne hi _, Pi.zero_apply]
    have ha : inv axis = axis := by
      have h : inv (-axis) = -inv axis := by
        funext i
        rw [Pi.neg_apply, inv_apply, inv_apply, Pi.neg_apply, radius_sq, radius_sq]
        simp only [Pi.neg_apply, neg_sq, mul_neg]
      exact neg_injective (h.symm.trans inv_axis)
    rw [hu, hv, UniqueCFT.Kelvin.inv_zero, zero_sub, inv_axis, hz hp, ha, sub_self, hz hf.2]
    simp only [mul_zero]
  by_cases hv : point 0 y + half = 0
  · have he : inv (y + half) - axis = 0 := by
      have h := mirror_length hu
      rw [hv, show radius (0 : Point 2) = 0 by simp [radius]] at h
      by_contra hn
      have h₁ := radius_sq_pos hu
      have h₂ := radius_sq_pos hn
      have h₃ := mul_pos h₁ h₂
      rw [← mul_pow, h] at h₃
      norm_num at h₃
    rw [he, hv, UniqueCFT.Kelvin.inv_zero, zero_sub, hz hp, hz hf.2]
    simp only [mul_zero]
  rw [mirror_inv hu hv, ← mul_assoc, ← mirror_length hu,
    Real.mul_rpow (radius_nonneg _) (radius_nonneg _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Reflection
end
