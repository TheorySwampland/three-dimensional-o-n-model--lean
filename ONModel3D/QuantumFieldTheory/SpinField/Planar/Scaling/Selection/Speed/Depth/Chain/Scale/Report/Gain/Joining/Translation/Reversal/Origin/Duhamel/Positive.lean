module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Quotient
import Mathlib.Tactic.Linarith

/-! The centering factor is computed in the actual positive trial. Every indicator and its complement have nonnegative weighted expectations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

open Filter Reference MeasureTheory
open Finset hiding expect
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Reflect.Readout (expect)
open Joining.Translation (Tilt Positive weight)
open Joining.Translation.Reversal.Origin (pin)
open Joining.Precision.Chart (valuation represents price exposed valuation_eq valuation_pos pull)
open scoped Classical

variable {A E : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [NormedAddCommGroup E] [NormedSpace ℝ E] {m N R : ℕ}
    {T : Tilt (Word A m)} {t : ℝ}
    (O : ContinuousMultilinearMap ℝ (fun _ : ↥(box N) => E) ℝ)
    (K : Word A m → Law A)
    (q : ↥(box N) → Word A m → E) (G : ↥(box N) → A → E)
    (hp : Positive T t)
    (hr : represents O K q (fun i => Joining.Precision.Chart.price T t i.val) G)
    (hq : ∀ x : ↥(box N) → Word A m, O (fun i => q i (x i)) = exposed T t (box N) x)

include hp hr hq in
theorem nonnegative {f : Word A N → ℝ} (hf : ∀ w, 0 ≤ f w) :
    0 ≤ valuation O G f := by
  rw [valuation_eq O K q G hp hr hq,expect]
  exact integral_nonneg fun w => mul_nonneg (hp.pos w).le (Law.mean_nonneg _ hf)

include hp hr hq in
theorem indicator (hR : box R ⊆ box N) (p : Word A R) :
    ∀ w, ‖Joining.Translation.Reversal.Origin.pin hR p w -
      average O G (Joining.Translation.Reversal.Origin.pin hR p)‖ ≤ 1 := by
  let f := Joining.Translation.Reversal.Origin.pin hR p
  have hb (w : Word A N) : 0 ≤ f w ∧ f w ≤ 1 := by
    simp only [f,Joining.Translation.Reversal.Origin.pin,pull]
    split <;> simp
  have hv := valuation_pos O K q G hp hr hq
  have hl : 0 ≤ average O G f :=
    div_nonneg (nonnegative O K q G hp hr hq fun w => (hb w).1) hv.le
  have hu : average O G f ≤ 1 := by
    rw [average,div_le_iff₀ hv,one_mul]
    have he := nonnegative O K q G hp hr hq
      (f := fun w => 1-f w) fun w => sub_nonneg.mpr (hb w).2
    simp only [valuation,mul_sub,sum_sub_distrib] at he
    exact sub_nonneg.mp he
  intro w
  change ‖f w - average O G f‖ ≤ 1
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [hl,hu,(hb w).1,(hb w).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
