module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Single
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Sum the untouched variations only after isolating the chosen leg. The final cost is linear in the number of gates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι] {Y : ι → Type}
    [∀ i, Fintype (Y i)] (Q : Model Ω) (T : ∀ i, Kernel Ω (Y i))
    (M : ι → Ω → Direction) (Z : Ω → Direction)

variable {k j : ℕ} {R : ℝ}

private theorem collect (E : Finset ι) (hR : 0 ≤ R)
    (hj : Fintype.card ι ≤ j)
    (h : ∀ i ∈ E, testNorm k 1 (term Q T M Z i) ≤ R⁻¹) :
    testNorm k 1 (∑ i ∈ E, term Q T M Z i) ≤ j * R⁻¹ := by
  refine (map_sum_le_sum ..).trans ((sum_le_sum h).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_univ E).trans hj))
    (inv_nonneg.mpr hR)

theorem all_distant (hR : 0 ≤ R) (hj : Fintype.card ι ≤ j)
    (h : ∀ i, testNorm k 1 (term Q T M Z i) ≤ R⁻¹) :
    testNorm k 1 (response Q T M Z - leading Q T M Z) ≤ j * R⁻¹ := by
  rw [response,add_sub_cancel_left]
  exact collect Q T M Z univ hR hj fun i _ => h i

theorem one_close (hR : 0 ≤ R) (hj : Fintype.card ι ≤ j)
    (i : ι) (h : ∀ b, b ≠ i → testNorm k 1 (term Q T M Z b) ≤ R⁻¹)
    (hi : testNorm k 1 (leading Q T M Z + term Q T M Z i -
      Q.law (others Q T M i * (M i*Z))) ≤ R⁻¹ + R⁻¹) :
    testNorm k 1 (response Q T M Z - Q.law (others Q T M i * (M i*Z))) ≤
      (j+2:ℝ) * R⁻¹ := by
  rw [response_eq Q T M Z i,add_sub_right_comm]
  have hv := collect Q T M Z (univ.erase i) hR hj fun b hb => h b (mem_erase.mp hb).1
  exact (map_add_le_add ..).trans ((add_le_add hi hv).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition
end
