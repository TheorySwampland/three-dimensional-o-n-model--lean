module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle.Mixed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! The acceleration deficit at one fixed orthonormal pair controls
every angular chord, with a constant independent of the radial scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion

open Filter Real
open scoped RealInnerProductSpace Topology


open QFTInfra.Foundation Stress.Geometry
open Shear.Angle (e pair_e arc arc_zero first second Isotropic Antipodal Ortho)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Point 2 → E} {x y : Point 2}

theorem angular_chord (hf : Shear.Angle.Regular F) (hi : Isotropic F) (hp : Antipodal F)
    (ho : Ortho x y) {t : ℝ} (ht : 0 ≤ t) :
    |‖F (arc x y t) - F x‖ ^ 2 - ‖first F (e 0) (e 1)‖ ^ 2 * sin t ^ 2| ≤
      Shear.Angle.deficit F * t ^ 3 := by
  have he := pair_e (show (0 : Fin 3) ≠ 1 by decide)
  have h := chord_bound (hi.stationary ho) (hp.period ho)
    (fun t => ((hf.smooth ho).differentiable (by simp) t).hasDerivAt)
    (fun t => ((hf.smooth_deriv ho).differentiable (by simp) t).hasDerivAt) ht
  simp only [Function.comp_apply, arc_zero] at h
  rw [Shear.Angle.deficit, hi.first_sq hf he ho, hi.second_sq hf he ho]
  exact h

theorem radius_perp_sq (hx : radius x = 1) (hy : radius y = 1) :
    radius (y - (x ⬝ᵥ y) • x) ^ 2 = 1 - (x ⬝ᵥ y) ^ 2 := by
  simp only [radius_sq, sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, dotProduct_comm y x]
  rw [← radius_sq, ← radius_sq, hx, hy]
  ring

theorem directions_chord (hf : Shear.Angle.Regular F) (hi : Isotropic F) (hp : Antipodal F)
    (hx : radius x = 1) (hy : radius y = 1) :
    |‖F y - F x‖ ^ 2 - ‖first F (e 0) (e 1)‖ ^ 2 * (1 - (x ⬝ᵥ y) ^ 2)| ≤
      Shear.Angle.deficit F * π ^ 3 := by
  let q := y - (x ⬝ᵥ y) • x
  have hr : radius q ^ 2 = 1 - (x ⬝ᵥ y) ^ 2 := radius_perp_sq hx hy
  have hd := Shear.Angle.deficit_nonneg hf hi hp
  by_cases hq : q = 0
  · have hs : (x ⬝ᵥ y) ^ 2 = 1 := by
      rw [hq, show radius (0 : Point 2) = 0 by simp [radius]] at hr
      linarith only [hr]
    have he : F y = F x := by
      have hv : y = (x ⬝ᵥ y) • x := sub_eq_zero.mp hq
      rcases sq_eq_one_iff.mp hs with h | h
      · rw [hv, h, one_smul]
      · rw [hv, h, neg_one_smul, hp x hx]
    rw [he, hs, sub_self, sub_self, mul_zero, sub_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), abs_zero]
    positivity
  have hq' := radius_pos hq
  let z := (radius q)⁻¹ • q
  have hz : radius z = 1 := by
    unfold z
    rw [radius_smul (inv_pos.mpr hq').le, inv_mul_cancel₀ hq'.ne']
  have hu : x ⬝ᵥ z = 0 := by
    unfold z q
    rw [dotProduct_smul, dotProduct_sub, dotProduct_smul, ← radius_sq, hx]
    simp
  have hcos : cos (arccos (x ⬝ᵥ y)) = x ⬝ᵥ y := by
    have ht := sq_nonneg (radius q)
    rw [hr] at ht
    exact cos_arccos (by nlinarith only [ht, sq_nonneg (x ⬝ᵥ y + 1)])
      (by nlinarith only [ht, sq_nonneg (x ⬝ᵥ y - 1)])
  have hsin : sin (arccos (x ⬝ᵥ y)) = radius q := by
    rw [sin_arccos, ← hr, Real.sqrt_sq hq'.le]
  have he : arc x z (arccos (x ⬝ᵥ y)) = y := by
    rw [arc, hcos, hsin, show z = (radius q)⁻¹ • q from rfl, smul_inv_smul₀ hq'.ne']
    exact add_sub_cancel _ _
  have h := angular_chord hf hi hp ⟨hx, hz, hu⟩ (arccos_nonneg (x ⬝ᵥ y))
  rw [he, hsin, hr] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (arccos_nonneg _) (arccos_le_pi _) 3) hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion
end
