module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.SumInner

/-! Interchange the finite sum of placed words with both convergent series of the reverse response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Precision.Shuffle (advance splitAt)
open scoped Classical
variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site}
    (D : Record F W η θ B X)
variable {A : Type} [Fintype A] (R : Reading W)
    (v : Site → A → ℝ) (S : Finset (Finset Site))
    (q : ∀ Y : Finset Site, (↥Y → A) → ℕ → N W)
    {m : ℕ} {t : ℂ}

theorem sum_divided {x : ℕ → N W}
    (h : ∀ Y ∈ S, ∀ w, (∀ j, HasSum (fun i => (N.eval W (q Y w j) (R θ i) : ℂ) * t^i)
      (continuation R θ (q Y w j) t)) ∧ HasSum
        (fun j => continuation R θ (q Y w (m+j)) t * t^j) (divided R θ (q Y w) m t))
    (hx : ∀ j, x j = ∑ Y ∈ S, ∑ w, wordCharge v Y w • q Y w j) :
    divided R θ x m t = ∑ Y ∈ S, ∑ w, (wordCharge v Y w : ℂ) * divided R θ (q Y w) m t := by
  refine HasSum.tsum_eq ((hasSum_sum fun Y hY => hasSum_sum fun w _ =>
    (h Y hY w).2.mul_left (wordCharge v Y w : ℂ)).congr_fun fun j => ?_)
  rw [hx,sum_continuation R v S q (m+j) (fun Y hY w => (h Y hY w).1 _)]
  simp only [sum_mul,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
