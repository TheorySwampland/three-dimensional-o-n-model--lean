module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Price

/-! Uniform summation over all active sets, roots, assignments and
frequencies on a fixed alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Bundle

open Finset
open Letter.Period.Magnetic.Packing (Grid chargeSet budget rate grid_total rate_pos term_nonneg)
open Letter.Period.Magnetic.Report (Active Mode Fourier chargeSet_pos zone)
open Precision.Activity (size)
open scoped Classical

variable {A E Θ : Type} [Fintype A] [Fintype Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m r : ℕ} {t Δ C D α z : ℝ} {b : Bundle A E m r t} {P : Fourier m A Θ Δ C}

def perLetter (A : Type) [Fintype A] (C D α : ℝ) :=
  C * budget (Fintype.card (Mode A) * (2*D) * rate 27 α) α

def cost (A : Type) [Fintype A] (C D α : ℝ) :=
  (Fintype.card A:ℝ) * perLetter A C D α

theorem output_apply (b : Bundle A E m r t) (P : Fourier m A Θ Δ C)
    (d : Children A E m) (a : A) :
    b.output P d a = ∑ θ, ∑ s : Active m t, ∑ j, ∑ i,
      P.coefficient a θ s.val j • (b.sweep s j i).output (d i) := by
  simp only [output,release,_root_.sum_apply,_root_.smul_apply]
  rw [sum_comm]
  refine sum_congr rfl fun θ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_comm

variable {d : Children A E m} (h : b.Priced P d D α z) (hC : 0 < C)
    (hD : 0 < D) (hz : 0 ≤ z) (hα : 0 ≤ α) (hu : 2*α < 3)

include h hC hD hz hα hu

theorem bound (a : A) : ‖b.output P d a‖ ≤ perLetter A C D α * z := by
  let M := (Fintype.card (Mode A):ℝ) * (2*D)
  have hM : 0 < M := by unfold M; positivity
  rw [output_apply]
  refine (norm_sum_le _ _).trans ((sum_le_sum (s := univ) fun θ _ =>
    (norm_sum_le _ _).trans (sum_le_sum (s := univ) fun s _ =>
      price_mode h hD hz a θ s)).trans ?_)
  simp only [← mul_sum]
  rw [← sum_mul,sum_coe_sort]
  exact (mul_le_mul (P.total a)
    (mul_le_mul_of_nonneg_left (grid_total hM hα hu (zone m t)) hz)
    (mul_nonneg hz (sum_nonneg fun s _ => (chargeSet_pos hM s).le)) hC.le).trans_eq
      (by unfold perLetter M; ring)

theorem bound_size : size (b.output P d) ≤ cost A C D α * z := by
  refine (sum_le_sum (s := univ) (fun a _ => bound h hC hD hz hα hu a)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,cost,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Bundle
end
