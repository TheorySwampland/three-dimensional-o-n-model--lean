module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Pin
import Mathlib.Tactic.Ring

/-! Center once at the positive experimental mean. The remaining denominator is the initial board pressure, which is the same pressure measured on the last box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

open Finset Network Network.Flow
open Joining.Translation.Reversal.Origin (difference pinError pin)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop (Course)
open Joining.Precision.Chart (valuation)
open Recovery.Letter (Word)
open scoped Classical

variable {κ A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Frame κ} {u r H δ : ℝ} {m n R N : ℕ}
    (C : Course F A m n u r H δ)
    (O : ContinuousMultilinearMap ℝ (fun _ : ↥(box N) => E) ℝ)
    (G : ↥(box N) → A → E)
    (v : Word A N → ℕ → ℝ) (f : Word A N → ℝ)

def average := valuation O G f / valuation O G (fun _ => 1)

def centered (j : ℕ) := ∑ w, v w j * (f w - average O G f)

theorem center (hp : 0 < valuation O G (fun _ => 1))
    (hs : C.source (box N) (fun _ => 1) ≠ 0)
    (he : ∀ w : Word A N, HasSum (v w)
      (O (fun i => G i (w i)) - C.numerator (box N) w)) :
    HasSum (centered O G v f) (Joining.Translation.Reversal.Origin.difference C O G f * C.source (box N) (fun _ => 1)) := by
  have hh := hasSum_sum (s := univ) fun w _ => (he w).mul_right (f w - average O G f)
  suffices hx : (∑ w, (O (fun i => G i (w i)) - C.numerator (box N) w) *
      (f w - average O G f)) = Joining.Translation.Reversal.Origin.difference C O G f * C.source (box N) (fun _ => 1) by
    rw [← hx]
    exact hh
  have hz : average O G f * valuation O G (fun _ => 1) = valuation O G f :=
    div_mul_cancel₀ _ hp.ne'
  rw [Joining.Translation.Reversal.Origin.difference,sub_mul _ _ (C.source (box N) (fun _ => 1)),div_mul_cancel₀ _ hs]
  change _ = average O G f * C.source (box N) (fun _ => 1) - C.source (box N) f
  rw [← sub_eq_zero]
  suffices h : (∑ w, (O (fun i => G i (w i)) - C.numerator (box N) w) *
      (f w - average O G f)) -
        (average O G f * C.source (box N) (fun _ => 1) - C.source (box N) f) =
        valuation O G f - average O G f * valuation O G (fun _ => 1) by
    rw [h,hz,sub_self]
  simp only [valuation,C.source_eq,mul_one,sub_mul,mul_sub,sum_sub_distrib,← sum_mul]
  ring

theorem pin_center (hp : 0 < valuation O G (fun _ => 1))
    (hs : C.source (box N) (fun _ => 1) ≠ 0)
    (he : ∀ w : Word A N, HasSum (v w)
      (O (fun i => G i (w i)) - C.numerator (box N) w))
    (hR : box R ⊆ box N) (p : Word A R) :
    HasSum (centered O G v (Joining.Translation.Reversal.Origin.pin hR p)) (Joining.Translation.Reversal.Origin.pinError C O G R p * C.source (box N) (fun _ => 1)) := by
  rw [Joining.Translation.Reversal.Origin.pinError,dite_eq_left hR]
  exact Duhamel.center C O G v _ hp hs he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
