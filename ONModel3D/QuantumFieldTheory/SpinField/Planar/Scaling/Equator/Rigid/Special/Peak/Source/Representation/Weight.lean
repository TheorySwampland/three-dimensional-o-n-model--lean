module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Diagonal.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed smooth factor removes both power singularities without depending on a chosen chart radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open scoped Topology ContDiff

open Motion
open Diagonal (price)
open Equator.Quiet.Sphere (chord)
open Equator.Quiet.Sphere renaming weight → density, weight_pos → density_pos

def damp (z q : Point 2) := chord 0 q ^ 2 * chord z q ^ 2

def Vanishes (z : Point 2) (f : Point 2 → ℝ) : Prop := SmoothTest f ∧ f 0 = 0 ∧ f z = 0

variable {z q : Point 2} {f g : Point 2 → ℝ} {C : ℝ}

theorem damp_nonneg (z q : Point 2) : 0 ≤ damp z q :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem damp_positive (hq : q ≠ 0) (hz : q ≠ z) : 0 < damp z q :=
  mul_pos (pow_pos (Cap.chord_positive hq.symm) 2) (pow_pos (Cap.chord_positive hz.symm) 2)

theorem damp_smooth (z : Point 2) : ContDiff ℝ ∞ (damp z) :=
  ((Cap.smooth_chord 0).pow 2).mul ((Cap.smooth_chord z).pow 2)

private theorem chord_sq (z q : Point 2) : chord z q ^ 2 ≤ 16 :=
  (pow_le_pow_left₀ (chord_mem z q).1 (chord_mem z q).2 2).trans_eq (by norm_num)

theorem damped (z : Point 2) (h : SmoothTest f) : Vanishes z (damp z * f) := by
  obtain ⟨B,hB⟩ := h.2
  refine ⟨⟨(damp_smooth z).mul h.1, 16*16*B, fun q => ?_⟩,
    by simp [damp,Cap.chord_self], by simp [damp,Cap.chord_self]⟩
  rw [Pi.mul_apply,abs_mul,abs_of_nonneg (damp_nonneg _ _)]
  exact mul_le_mul (mul_le_mul (chord_sq _ _) (chord_sq _ _) (sq_nonneg _) (by norm_num))
    (hB q) (abs_nonneg _) (by norm_num)

private theorem residual_bound (z q : Point 2) :
    Cap.singular (chord z q) * chord z q ^ 2 ≤ 4 := by
  rcases (chord_mem z q).1.eq_or_lt with he|he
  · rw [← he]; norm_num
  rw [Cap.singular,← Real.rpow_natCast,← Real.rpow_add he]
  exact (Real.rpow_le_rpow he.le (chord_mem z q).2 (by norm_num)).trans
    (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))

theorem damp_price (hC : 0 ≤ C) (z q : Point 2) :
    damp z q * price C z q ≤ density 3 q * (density 3 z * C * 128) := by
  have h₀ := mul_le_mul (residual_bound 0 q) (chord_sq z q) (sq_nonneg _) (by norm_num)
  have hz := mul_le_mul (residual_bound z q) (chord_sq 0 q) (sq_nonneg _) (by norm_num)
  have he : damp z q * (Cap.singular (chord 0 q) + Cap.singular (chord z q)) ≤ 128 := by
    unfold damp
    linarith only [h₀,hz]
  have hr := mul_le_mul_of_nonneg_left he (mul_nonneg (density_pos 3 q).le
    (mul_nonneg (density_pos 3 z).le hC))
  unfold price
  convert hr using 1 <;> ring

theorem lower_cost (h : Vanishes z f) (C : ℝ) :
    Integrable (fun q => |f q| * price C z q) := by
  obtain ⟨B,hB⟩ := h.1.2
  have hi := Cap.integrable_area.mp ((Cap.oscillation_integrable
    (h.1.1.of_le (by simp)) hB h.2.1 z).const_mul (density 3 z * C))
  refine hi.congr (.of_forall fun q => ?_)
  simp only [Cap.oscillation,h.2.2,sub_zero,price]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation
end
