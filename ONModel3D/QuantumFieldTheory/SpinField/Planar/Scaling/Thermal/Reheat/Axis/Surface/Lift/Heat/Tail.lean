module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Comparison.Margin.Plane
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Comparison.Margin.Plane
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Strict growth controls the total covariance over all positive
and negative nonzero time steps of the same size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift

open Critical
open Equator.Rigid (line)
open Equator.Rigid.Special.Axis.Transfer (tail)

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c A : ℝ}
    (hS : IsRawField S) (hg : Growth η c A) (hη : 0 < η) (hc : 0 < c)
    (hA : 0 < A) (hQ : Q ∈ family S) (hline : Strict (line Q) η)

include hline

theorem tail_term_nonneg {s : ℝ} (hs : 0 < s) (m : ℤ) :
    0 ≤ if m = 0 then (0:ℝ) else line Q (2*s*|(m:ℝ)|) := by
  split_ifs with hm
  · exact le_rfl
  · have : (m:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    exact (hline.positive _ (by positivity)).le

theorem tail_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ tail Q s :=
  tsum_nonneg (tail_term_nonneg hline hs)

private theorem tail_term : ∃ η > (0:ℝ), ∃ C > (0:ℝ), ∀ s > (0:ℝ), ∀ m : ℤ,
    (if m = 0 then 0 else line Q (2*s*|(m:ℝ)|)) ≤ C * line Q (2*s) * |(m:ℝ)| ^ (-(1+η)) := by
  have h := hline
  obtain ⟨c,C,hc,_,hb⟩ := h.growth
  refine ⟨η,h.gap,c⁻¹,inv_pos.mpr hc,fun s hs m => ?_⟩
  have hs' : 0 < 2*s := mul_pos two_pos hs
  have hl := h.positive _ hs'
  split_ifs with hm
  · positivity
  have hm' : 1 ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have hm₀ : 0 < |(m:ℝ)| := one_pos.trans_le hm'
  have hh := (hb (2*s) (2*s*|(m:ℝ)|) hs' (le_mul_of_one_le_right hs'.le hm')).1
  rw [mul_div_cancel_left₀ _ hs'.ne'] at hh
  rw [Real.rpow_neg hm₀.le]
  have hq := Real.rpow_pos_of_pos hm₀ (1+η)
  rw [show c⁻¹ * line Q (2*s) * (|(m:ℝ)| ^ (1+η))⁻¹ =
    line Q (2*s) / (c * |(m:ℝ)| ^ (1+η)) by field_simp]
  exact (le_div_iff₀ (mul_pos hc hq)).mpr ((mul_comm _ _).trans_le hh)

theorem tail_summable {s : ℝ} (hs : 0 < s) :
    Summable (fun m : ℤ => if m = 0 then (0:ℝ) else line Q (2*s*|(m:ℝ)|)) := by
  obtain ⟨η,hη,C,_,hb⟩ := tail_term hline
  exact Summable.of_nonneg_of_le (tail_term_nonneg hline hs) (hb s hs)
    ((Real.summable_abs_int_rpow (show 1 < 1+η by linarith only [hη])).mul_left _)

include hS hg hη hc hA hQ in
theorem tail_bound : ∃ C ≥ (0:ℝ), ∀ s : ℝ, 0 < s → s ≤ 1 → tail Q s ≤ C * s ^ (-(2:ℝ)) := by
  obtain ⟨δ,hδ,C,hC,hb⟩ := tail_term hline
  obtain ⟨B,hB,hB'⟩ := Reheat.Axis.line_bound hS hg hη hc hA hQ hline
  have hz := Real.summable_abs_int_rpow (show 1 < 1+δ by linarith only [hδ])
  let Z := ∑' m : ℤ, |(m:ℝ)| ^ (-(1+δ))
  have hZ : 0 ≤ Z := tsum_nonneg fun m => Real.rpow_nonneg (abs_nonneg _) _
  refine ⟨C*(2*B)*Z,by positivity,fun s hs hs' => ?_⟩
  have h₁ : line Q (2*s) ≤ 2*B*s^(-(2:ℝ)) := by
    have hu : (2*s) ^ (-(3/2:ℝ)) ≤ s ^ (-(2:ℝ)) :=
      (Real.rpow_le_rpow_of_nonpos hs (by linarith only [hs]) (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_ge hs hs' (by norm_num))
    have hv : 1 ≤ s ^ (-(2:ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs hs' (by norm_num)
    refine (hB' _ (mul_pos two_pos hs)).trans ?_
    have := mul_le_mul_of_nonneg_left (add_le_add hv hu) hB
    linarith only [this]
  calc
    _ ≤ ∑' m : ℤ, C * line Q (2*s) * |(m:ℝ)| ^ (-(1+δ)) :=
      (tail_summable hline hs).tsum_le_tsum (hb s hs) (hz.mul_left _)
    _ = C * line Q (2*s) * Z := tsum_mul_left
    _ ≤ C * (2*B*s^(-(2:ℝ))) * Z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hC.le) hZ
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift
end
