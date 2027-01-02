module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Series

/-! Adding back the finite collection of probed prices does not lower the vanishing order on any activated support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset Filter Metric Reference
open Reflect.Readout (Reads)
open Shield.Frontier.Letter.Activation.Record (forgetWord)
open Translation.Attach (sheet)
open scoped Classical Topology
variable {A : Type} [MeasurableSpace A] [Nonempty A]
    {X M : Finset Site} (T : Tilt A) {F : Test A} {δ K s : ℝ}
variable [Fintype A] {L : (↥M → A) → ℂ → Finset Site → ℂ} {α : ℝ → ℂ}
variable {T' : Tilt A} {L' : (↥M → A) → ℂ → Finset Site → ℂ}
    {p k i : ℕ} {B C ε : ℝ} {ξ : ℂ}

theorem combine_order (hd : T.Disk δ K)
    (hL : ∀ w, AnalyticAt ℂ (fun z => L w z X) 0)
    (ho : ∀ w, ∀ j < X.card, coeff (fun z => L w z X) j = 0) (hi : i < X.card) :
    coeff (fun z => combine T M F L z X) i = 0 := by
  let f (w : ↥M → A) (z : ℂ) := (F (Translation.complete M w) : ℂ) * touch T M w z
  have hf (w) : AnalyticAt ℂ (f w) 0 :=
    analyticAt_const.mul (touch_analytic T hd (mem_ball_self hd.pos) w)
  have he : (fun z => combine T M F L z X) = ∑ w, f w * fun z => L w z X := by
    funext z
    simp only [combine,Finset.sum_apply,Pi.mul_apply,f]
  rw [he,coeff_sum (fun w _ => (hf w).mul (hL w))]
  refine sum_eq_zero fun w _ => ?_
  rw [coeff_mul (hf w) (hL w)]
  exact sum_eq_zero fun j _ => by rw [ho w _ (by omega),mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
