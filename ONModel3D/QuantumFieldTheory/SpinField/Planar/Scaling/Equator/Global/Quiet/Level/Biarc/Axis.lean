module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Rotate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Align a frame centre by two elementary rotations. Its height
bound gives a uniform bound on the meridian parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc

open Real Set
open UniqueCFT.Entropy.Sweep (direction norm_mul_direction)
open scoped RealInnerProductSpace

theorem Turn.untilt (q : ℝ) (x : Space) :
    (Turn.tilt q).act ((Turn.tilt (-q)).act x) = x := by
  simp only [Turn.tilt,Turn.meridian,triple_zero,triple_one,triple_two]
  apply space_ext
  · rw [triple_zero,neg_sq]
    field_simp
    ring
  · rw [triple_one,neg_sq]
    field_simp
    ring
  · rfl

theorem Turn.unturn (u : Circle) (x : Space) :
    (Turn.axial u).act ((Turn.axial u⁻¹).act x) = x := by
  have h : (u:ℂ).re^2+(u:ℂ).im^2 = 1 := by
    rw [sq,sq,← Complex.normSq_apply,Circle.normSq_coe]
  simp only [Turn.axial,Turn.longitude,triple_zero,triple_one,triple_two,
    Circle.coe_inv_eq_conj,Complex.conj_re,Complex.conj_im]
  apply space_ext
  · rfl
  · rw [triple_one]
    linear_combination x 1 * h
  · rw [triple_two]
    linear_combination x 2 * h

private theorem solve {a b : ℝ} (ha : -(3/4:ℝ) ≤ a) (h : a^2+b^2 = 1) :
    ∃ q : ℝ, |q| ≤ 4 ∧ (Turn.tilt q).act north = triple a b 0 := by
  let q := b/(1+a)
  have hd : 0 < 1+a := by linarith only [ha]
  have he : (1+q^2)*(1+a) = 2 := by
    unfold q
    field_simp
    linarith only [h]
  have hq : |q| ≤ 4 := by
    rw [← sq_le_sq₀ (abs_nonneg q) (by norm_num),sq_abs]
    linarith only [he,mul_le_mul_of_nonneg_left ha (sq_nonneg q),ha]
  have hv : (1-q^2)/(1+q^2) = a := by
    rw [div_eq_iff (by positivity)]
    linarith only [he]
  have hu : 2*q/(1+q^2) = b := by
    rw [div_eq_iff (by positivity),show b = q*(1+a) from (div_mul_cancel₀ _ hd.ne').symm]
    linarith only [congrArg (fun t => t*q) he]
  refine ⟨q,hq,?_⟩
  simp only [Turn.tilt,Turn.meridian,north,triple_zero,triple_one,triple_two,
    hv,hu,mul_one,mul_zero,sub_zero,add_zero]

theorem align {x : Space} (hx : ⟪x,x⟫ = 1) (ha : -(3/4:ℝ) ≤ x 0) :
    ∃ (u : Circle) (q : ℝ), |q| ≤ 4 ∧ x = (Turn.axial u).act ((Turn.tilt q).act north) := by
  let z : ℂ := ⟨x 1,x 2⟩
  have hz : (x 0)^2+‖z‖^2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,sq,← add_assoc]
    rw [dot,Matrix.vec3_dotProduct] at hx
    exact hx
  obtain ⟨q,hq,he⟩ := solve ha hz
  refine ⟨direction z,q,hq,?_⟩
  rw [he]
  have hr := congrArg Complex.re (norm_mul_direction z)
  have hi := congrArg Complex.im (norm_mul_direction z)
  rw [Complex.re_ofReal_mul] at hr
  rw [Complex.im_ofReal_mul] at hi
  simp only [Turn.axial,Turn.longitude,triple_zero,triple_one,triple_two,mul_zero,sub_zero,add_zero]
  exact space_ext rfl (hr.symm.trans (mul_comm ..)) (hi.symm.trans (mul_comm ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc
end
