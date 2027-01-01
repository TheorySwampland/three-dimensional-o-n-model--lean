module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Assigned

/-! Sum the actual forward continuation of a finite word expansion, retaining its complex scalar powers. -/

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

theorem sum_continuation (j : ℕ)
    (h : ∀ Y ∈ S, ∀ w, HasSum (fun i => (N.eval W (q Y w j) (R θ i) : ℂ) * t^i)
      (continuation R θ (q Y w j) t)) :
    continuation R θ (∑ Y ∈ S, ∑ w, wordCharge v Y w • q Y w j) t =
      ∑ Y ∈ S, ∑ w, (wordCharge v Y w : ℂ) * continuation R θ (q Y w j) t := by
  refine HasSum.tsum_eq ((hasSum_sum fun Y hY => hasSum_sum fun w _ =>
    (h Y hY w).mul_left (wordCharge v Y w : ℂ)).congr_fun fun i => ?_)
  simp only [map_sum,_root_.sum_apply,map_smul,_root_.smul_apply,smul_eq_mul,
    Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
