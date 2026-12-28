module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Letter.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Joint noise of a finite vector of magnetic readings.
The colors and windows can share each private letter. Only the
independence between different child cells is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Noise

open Layer.Match
open UniqueCFT.Report (Law)

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    (p : I → Law A) (w : J → I → ℝ) (H : J → A → ℝ) {b : ℝ}

def column (i : I) (a : A) (j : J) := w j i * H j a

omit [Fintype A] [Fintype I] in
theorem column_le (hb : 0 ≤ b) (hw : ∀ j i, |w j i| ≤ b) (hH : ∀ j a, |H j a| ≤ 1)
    (i : I) (a : A) : ‖column w H i a‖ ≤ b := by
  refine (pi_norm_le_iff_of_nonneg hb).mpr fun j => ?_
  rw [column,Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hH j a)).trans (hw j i)

omit [Fintype A] in
theorem input_column (y : I → A) (j : J) :
    input (column w H) y j = Draw.sample (H j) (w j) y := by
  rw [input,Finset.sum_apply]
  rfl

theorem expected_column (j : J) :
    expected p (column w H) j = Draw.expected p (H j) (w j) := by
  simp only [expected,Finset.sum_apply,center,Pi.smul_apply,smul_eq_mul,column,Draw.expected,
    Law.mean,Finset.mul_sum,mul_left_comm (w j _)]

theorem noise_column (y : I → A) (j : J) :
    noise p (column w H) y j =
      Draw.sample (H j) (w j) y - Draw.expected p (H j) (w j) := by
  rw [← input_column,← expected_column,← centered p,Pi.add_apply,add_sub_cancel_left]

variable [DecidableEq I]

private theorem norm_sq_le (x : J → ℝ) : ‖x‖^2 ≤ ∑ j, (x j)^2 := by
  have hp := Finset.sum_nonneg (s := Finset.univ) (fun j _ => sq_nonneg (x j))
  refine (Real.le_sqrt (norm_nonneg _) hp).mp ?_
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => ?_
  apply (Real.le_sqrt (norm_nonneg _) hp).mpr
  rw [Real.norm_eq_abs,sq_abs]
  exact Finset.single_le_sum (f := fun k => (x k)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

private theorem mean_sq {D : Type} [Fintype D] (q : Law D) (u : D → ℝ) :
    (q.mean u)^2 ≤ q.mean (fun d => (u d)^2) := by
  have h := q.mean_nonneg (f := fun d => (u d)^2 - (2*q.mean u) * u d + (q.mean u)^2)
    (fun d => by linarith only [sq_nonneg (u d - q.mean u)])
  rw [Law.mean_add,Law.mean_sub,Law.mean_const_mul,Law.mean_const] at h
  linarith only [h]

theorem size_sq (hw : ∀ j i, |w j i| ≤ b) (hH : ∀ j a, |H j a| ≤ 1) :
    (size p (column w H))^2 ≤
      Fintype.card J * (4 * (Fintype.card I * b^2)) := by
  refine (mean_sq _ _).trans (((Law.array p).mean_mono (fun y =>
    norm_sq_le (noise p (column w H) y))).trans ?_)
  simp_rw [noise_column,Law.mean_sum]
  rw [← Finset.card_univ,← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_
  refine (Draw.variance p (H j) (w j) (hH j)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← Finset.card_univ,← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hw j i) 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Noise
end
