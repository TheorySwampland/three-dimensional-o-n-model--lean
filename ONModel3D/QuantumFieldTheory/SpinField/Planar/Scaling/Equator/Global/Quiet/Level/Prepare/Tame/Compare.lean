module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Tame.Cap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Mean square stability of exponentials of tame readings. A square
bound on the change of the exponent suffices for the comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tame

open Filter MeasureTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {κ σ A : ℝ}
    {X Y D : Ω → ℝ}

theorem exp_pair (x y : ℝ) :
    (exp x - exp y)^2 ≤ |x-y| * exp (2*|x|) + |x-y| * exp (2*|y|) := by
  have hh {u v : ℝ} (h : v ≤ u) : (exp u - exp v)^2 ≤ |u-v| * exp (2*|u|) := by
    rw [abs_of_nonneg (sub_nonneg.mpr h),two_mul,exp_add,← mul_assoc,sq]
    exact mul_le_mul ((exp_difference u v).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (le_abs_self _)) (sub_nonneg.mpr h)))
      ((sub_le_self _ (exp_pos _).le).trans (exp_le_exp.mpr (le_abs_self _)))
      (sub_nonneg.mpr (exp_le_exp.mpr h)) (mul_nonneg (sub_nonneg.mpr h) (exp_pos _).le)
  rcases le_total y x with h|h
  · exact (hh h).trans (le_add_of_nonneg_right (by positivity))
  rw [sub_sq_comm,abs_sub_comm]
  exact (hh h).trans (le_add_of_nonneg_left (by positivity))

theorem weighted (hκ : 0 < κ) (hσ : 0 < σ) (h : Tame P κ σ X)
    (hD : MemLp D 2 P) (hA : 0 < A) (hb : (∫ w, D w ^ 2 ∂P) ≤ A^2) :
    Integrable (fun w => |D w| * exp (2*|X w|)) P ∧
    (∫ w, |D w| * exp (2*|X w|) ∂P) ≤ A * (2 * exp (4 * (σ^2/(2*κ)))) := by
  have hm := continuous_exp.comp_aestronglyMeasurable (h.measurable.norm.const_mul 2)
  obtain ⟨hi,he⟩ := h.exp_abs hκ hσ 4
  have hh (w : Ω) : exp (2*|X w|)^2 = exp (4*|X w|) := by
    rw [sq,← exp_add]
    congr 1
    ring
  refine integral_mul_le (f := fun w => |D w|) (g := fun w => exp (2*|X w|))
    hA (by positivity) hD.aestronglyMeasurable.norm hm ?_ ?_ ?_ ?_
  · simp only [sq_abs]
    exact hD.integrable_sq
  · simp only [hh]
    exact hi
  · simpa only [sq_abs] using hb
  · simp only [hh]
    refine he.trans ?_
    rw [mul_pow,sq (exp _),← exp_add]
    have he' : 4^2 * σ^2 / (4*κ) = 4 * (σ^2/(2*κ)) + 4 * (σ^2/(2*κ)) := by ring
    rw [he']
    exact mul_le_mul_of_nonneg_right (by norm_num) (exp_pos _).le

theorem compare (hκ : 0 < κ) (hσ : 0 < σ) (hx : Tame P κ σ X) (hy : Tame P κ σ Y)
    (hD : MemLp (X-Y) 2 P) (hA : 0 < A) (hb : (∫ w, (X w - Y w)^2 ∂P) ≤ A^2) :
    (∫ w, (exp (X w) - exp (Y w))^2 ∂P) ≤ 4 * A * exp (4 * (σ^2/(2*κ))) := by
  obtain ⟨hi,he⟩ := weighted hκ hσ hx hD hA hb
  obtain ⟨hj,hf⟩ := weighted hκ hσ hy hD hA hb
  have hk := ((hx.exp_mem hκ hσ).sub (hy.exp_mem hκ hσ)).integrable_sq
  refine (integral_mono hk (hi.add hj) (fun w => exp_pair (X w) (Y w))).trans ?_
  simp only [Pi.add_apply,integral_add hi hj]
  linarith only [he,hf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tame
