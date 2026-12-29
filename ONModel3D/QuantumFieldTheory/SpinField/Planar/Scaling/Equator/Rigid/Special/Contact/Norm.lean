module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Size of the radial and special conformal boundary terms

Polarize the quadratic Ward field at the center of the puncture.
Its mixed term is bilinear and the remaining quadratic term gains
one physical radius after multiplication by the cutoff gradient. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

open Critical QFTInfra.Foundation
open Selection.Observation.Estimate
open Ward.Detector (point)
open Trace.Motion (special)
open Stress.Fixed.Construction.Displacement renaming step → axis

open Discrete.Cover.Interpolation (point_norm)
open UniqueCFT (wardVector sqLength)
open Finset

variable {m : ℕ} {z : Site}

private theorem shifted_norm (hm : 0 < m) (a : Spacing) {w : Site}
    (hw : w ∈ box (2*m+2)) : ‖point a w‖ ≤ 4 * (a.val * m) := by
  rw [point_norm]
  refine (mul_le_mul_of_nonneg_left ((mem_box_norm.mp hw).trans
    (Nat.cast_le.mpr (by omega : 2*m+2 ≤ 4*m))) a.property.le).trans_eq ?_
  push_cast
  ring

private theorem component (x : Point 2) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i

private theorem field_zero (j : Fin 3) : special.field 0 j = 0 := by
  simp [Trace.Motion.field,wardVector,sqLength]

private theorem quadratic_le (hm : 0 < m) (a : Spacing) (j : Fin 3)
    {w : Site} (hw : w ∈ box (2*m+2)) :
    |special.field (point a w) j| ≤ 80 * (a.val * m)^2 :=
  ((component _ _).trans (field_bound _)).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (shifted_norm hm a hw) 2)
    (by norm_num : (0:ℝ) ≤ 5)).trans_eq (by ring))

theorem kernel_linear (hm : 0 < m) (hz : z ∈ offsets m) (a : Spacing) (i j : Fin 3) :
    |kernel a m (linear a) i j z| ≤ 4 := by
  refine (kernel_bound hm hz a _ i j (B := 4 * (a.val*m)) (fun w hw =>
    (component _ _).trans (shifted_norm hm a hw))).trans_eq ?_
  exact mul_div_cancel_right₀ _ (mul_pos a.property (Nat.cast_pos.mpr hm)).ne'

theorem kernel_quadratic (hm : 0 < m) (hz : z ∈ offsets m) (a : Spacing) (i j : Fin 3) :
    |kernel a m (increment a 0) i j z| ≤ 80 * (a.val*m) := by
  refine (kernel_bound hm hz a _ i j (B := 80 * (a.val*m)^2) (fun w hw => ?_)).trans_eq ?_
  · rw [increment,zero_add,field_zero,sub_zero]
    exact quadratic_le hm a j hw
  rw [sq,← mul_assoc,mul_div_cancel_right₀ _ (mul_pos a.property (Nat.cast_pos.mpr hm)).ne']

private theorem expansion (p x : Point 2) (j : Fin 3) :
    special.field (p+x) j - special.field p j - special.weight p * x j =
      (2*x 0*p j - 2*(∑ k : Fin 3, p k*x k)*((Pi.single 0 1 : Point 2) j)) + special.field x j := by
  have hlen (y : Point 2) : sqLength y = ∑ k : Fin 3, y k*y k := rfl
  simp only [Trace.Motion.field,Trace.Motion.weight,wardVector,hlen,single_dotProduct,
    one_mul,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  simp only [Fin.sum_univ_three]
  ring

private theorem cross (p x : Point 2) (j : Fin 3) :
    |2*x 0*p j - 2*(∑ k : Fin 3, p k*x k)*((Pi.single 0 1 : Point 2) j)| ≤ 8 * ‖p‖ * ‖x‖ := by
  have hd : |∑ k : Fin 3, p k*x k| ≤ 3 * (‖p‖ * ‖x‖) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => ‖p‖ * ‖x‖)
      fun k _ => ?_).trans_eq ?_)
    · rw [abs_mul]
      exact mul_le_mul (component p k) (component x k) (abs_nonneg _) (norm_nonneg _)
    simp
  have he : |(Pi.single 0 1 : Point 2) j| ≤ 1 := by simp [Pi.single_apply]; split <;> norm_num
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ))]
  refine (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left (component x 0) zero_le_two)
      (component p j) (abs_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left hd zero_le_two) he
      (abs_nonneg _) (by positivity))).trans_eq ?_
  ring

theorem kernel_remainder (hm : 0 < m) (hz : z ∈ offsets m) (a : Spacing) (p : Point 2)
    (i j : Fin 3) :
    |kernel a m (remainder a p) i j z| ≤ 64 * ‖p‖ + 80 * (a.val*m) := by
  let R := a.val * m
  have hR : 0 < R := mul_pos a.property (Nat.cast_pos.mpr hm)
  refine (kernel_bound hm hz a _ i j (B := (64 * ‖p‖ + 80 * R) * R) ?_).trans_eq
    (mul_div_cancel_right₀ _ hR.ne')
  intro w hw
  rw [remainder,increment,linear,expansion]
  refine (abs_add_le ..).trans ((add_le_add ((cross p _ j).trans
    (mul_le_mul_of_nonneg_left (shifted_norm hm a hw) (by positivity)))
    (quadratic_le hm a j hw)).trans ?_)
  change 8 * ‖p‖ * (4 * R) + 80 * R ^ 2 ≤ _
  linarith only [mul_nonneg (norm_nonneg p) hR.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole
end
