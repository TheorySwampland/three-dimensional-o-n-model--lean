module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Pattern

/-! # One-cell cutoff differences in coordinates of a puncture

The two shifted coefficients vanish off the enlarged annulus and
the common size bound loses only the inverse physical radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

open Critical QFTInfra.Foundation
open Selection.Observation.Estimate
open Ward.Detector (point)
open Trace.Motion (special)
open Stress.Fixed.Construction.Displacement renaming step → axis

open Discrete.Cover (box_le)
open Stress.Fixed.Construction.Displacement (step_mem negative_mem)

variable {m : ℕ} {z : Site}

theorem kernel_zero (hm : 0 < m) (hz : z ∉ offsets m) (a : Spacing)
    (f : Fin 3 → Site → ℝ) (i j : Fin 3) : kernel a m f i j z = 0 := by
  by_cases hy : z ∈ box (2*m+1)
  · have hi : z ∈ box (m-1) := by
      by_contra he
      exact hz (Finset.mem_sdiff.mpr ⟨hy,he⟩)
    have hp : z + axis i ∈ box m := box_le (by omega : m-1+1 ≤ m)
      (Stress.Fixed.Construction.Displacement.add_mem (r := m-1) hi (step_mem i))
    have hn : z - axis i ∈ box m := by
      rw [sub_eq_add_neg]
      exact box_le (by omega : m-1+1 ≤ m)
        (Stress.Fixed.Construction.Displacement.add_mem (r := m-1) hi (negative_mem i))
    simp [kernel,Contact.cut_one hm hp,Contact.cut_one hm hn,
      Contact.cut_one hm (box_le (Nat.sub_le _ _) hi)]
  obtain ⟨hp,hn⟩ := Contact.inactive hm hy i
  simp [kernel,hp,hn,Contact.cut_zero hm (fun h => hy (box_le (Nat.le_succ _) h))]

private theorem single_step (m : ℕ) {y z : Site} (h : ‖y-z‖ ≤ 1) :
    |Contact.cut m y - Contact.cut m z| ≤ 1 / m := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans
    (max_le ?_ ?_))
  · rw [sub_sub_sub_cancel_left,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),
      abs_sub_comm]
    exact div_le_div_of_nonneg_right ((abs_norm_sub_norm_le _ _).trans h) (Nat.cast_nonneg _)
  simp

theorem kernel_bound (hm : 0 < m) (hz : z ∈ offsets m) (a : Spacing)
    (f : Fin 3 → Site → ℝ) (i j : Fin 3) {B : ℝ}
    (h : ∀ w ∈ box (2*m+2), |f j w| ≤ B) : |kernel a m f i j z| ≤ B / (a.val * m) := by
  have hi := (Finset.mem_sdiff.mp hz).1
  have hp := h (z + axis i) (Stress.Fixed.Construction.Displacement.add_mem
    (r := 2*m+1) (s := 1) hi (step_mem i))
  have hn := h (z + -axis i) (Stress.Fixed.Construction.Displacement.add_mem
    (r := 2*m+1) (s := 1) hi (negative_mem i))
  rw [← sub_eq_add_neg] at hn
  have hp' : ‖z + axis i - z‖ ≤ 1 := by rw [add_sub_cancel_left]; exact Contact.axis_norm i
  have hn' : ‖z - axis i - z‖ ≤ 1 := by
    rw [sub_right_comm,sub_self,zero_sub,norm_neg]
    exact Contact.axis_norm i
  have ha : 0 < a.val := a.property
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [kernel,abs_mul,abs_div,abs_inv,abs_of_pos ha,abs_of_pos (by norm_num : 0 < (2:ℝ))]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity : 0 ≤ a.val⁻¹ / 2)).trans ?_
  rw [abs_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul (single_step m hp') hp (abs_nonneg _) (by positivity))
    (mul_le_mul (single_step m hn') hn (abs_nonneg _) (by positivity)))
    (by positivity : 0 ≤ a.val⁻¹ / 2)).trans_eq ?_
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole
end
