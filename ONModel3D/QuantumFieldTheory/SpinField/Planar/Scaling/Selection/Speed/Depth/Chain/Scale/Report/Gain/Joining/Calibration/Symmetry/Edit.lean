module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Letter

/-! A conjugate of the edit has the same support and price bound.
Average the conjugated linear maps before the correction is applied
to any child activity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry

open Finset
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 digit)
open scoped Classical

variable {A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m r : ℕ} (β : Group3 →* Equiv.Perm A) (R : Group3 → E →L[ℝ] E)
    (P : Adjustment A E m r)

def turn (g : Group3) : Adjustment A E m r where
  read i w a := (P.read ((digit g.1 m).symm i) (pull β g m w) ((β g).symm a)).comp
    (letter β R g)
  inner i v w w' hw a := P.inner _ _ _ _ (same β g w w' hw) _
  zero i w v hv := by
    simp only [ContinuousLinearMap.comp_apply]
    rw [Equiv.sum_comp (β g).symm (fun a => P.read ((digit g.1 m).symm i)
      (pull β g m w) a (letter β R g v))]
    exact P.zero _ _ _ (by rw [letter_total,hv,map_zero])

def average : Adjustment A E m r where
  read := (Fintype.card Group3:ℝ)⁻¹ • ∑ g, (turn β R P g).read
  inner i v w w' hw a := by
    simp only [Pi.smul_apply,Finset.sum_apply,_root_.smul_apply,_root_.sum_apply]
    exact congrArg (_ • ·) (sum_congr rfl fun g _ => (turn β R P g).inner i v w w' hw a)
  zero i w v hv := by
    simp only [Pi.smul_apply,Finset.sum_apply,_root_.smul_apply,_root_.sum_apply,← smul_sum]
    rw [sum_comm]
    simp only [fun g => (turn β R P g).zero i w v hv,sum_const_zero,smul_zero]

theorem turn_le (h : ∀ g, ‖R g‖ ≤ 1) (g : Group3) :
    ‖(turn β R P g).read‖ ≤ ‖P.read‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun w =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a => ?_
  let j := (digit g.1 m).symm i
  let y := pull β g m w
  let b := (β g).symm a
  exact ((P.read j y b).opNorm_comp_le (letter β R g)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (letter_bound β R h g)).trans
      ((norm_le_pi_norm _ b).trans ((norm_le_pi_norm _ y).trans (norm_le_pi_norm _ j))))

theorem average_fee (h : ∀ g, ‖R g‖ ≤ 1) : (average β R P).fee ≤ P.fee := by
  unfold Adjustment.fee
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ zero_le_two)
    (Nat.cast_nonneg _)
  simp only [average]
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (Fintype.card Group3:ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum fun g _ => turn_le β R P h g)) (by positivity)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry
end
