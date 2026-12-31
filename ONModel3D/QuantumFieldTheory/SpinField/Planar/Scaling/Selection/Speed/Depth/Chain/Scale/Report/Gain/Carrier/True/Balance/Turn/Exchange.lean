module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Turn.Pair

/-! A common bound for all exchange errors, independent of the number of possible observed words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference NonGaussian UniqueCFT.Report
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Meet.Restart.Layer (translate)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {hq : ∀ S x, 0 < entries q S x} {hh : Homogeneous q}
    {P : Precision} {k N n i j : ℕ} {X Y Z : Hilbert q}
variable {W : Type} [Fintype W] {p : Law (Word W N)} {p' : Law (Word W n)}
    {b : W → A} {F G : Word W N → ℝ} {f : Word W n → ℝ} {v : Site} {l a m : ℕ}

theorem Image.exchange (h : Image p (table q hq (box N)) (terminal b))
    (hh : Homogeneous q) (hk : 0 < k)
    (hN : l ≤ N) (hl : l ≤ a) (hl' : l ≤ m) (hw : Within P a) (hw' : Within P m)
    {R C : Site → Word W N → ℝ}
    (hb : ∀ v ∈ box l, ∀ x, |R v x| ≤ P.H^i)
    (hr : ∀ v ∈ box a, v ∉ box l → Moment p k (P.err i) (Balance.expect p (terminal b) (R v)))
    (hc : ∀ v ∈ box m, v ∉ box l → Moment p k (P.err i) (Balance.expect p (terminal b) (C v)))
    (he : ∀ v ∈ box l, NormLE q k (P.err i)
      (predictor p b hq (C (-v)) - translate hh (-v) (predictor p b hq (R v)))) :
    Turn P hh hq k N (i+3)
      (predictor p b hq (fun x => ∑ v ∈ box a, R v x) -
       predictor p b hq (fun x => ∑ v ∈ box m, C v x)) := by
  have hp := Turn.pair (R := fun v => predictor p b hq (R v))
    (C := fun v => predictor p b hq (C v)) hh hk hN (hw.lower hl)
    (fun v _ => prediction_fixed p b hq (R v))
    (fun v hv => h.prediction hk (Moment.uniform _ _ (P.pow_pos _).le (hb v hv))) he
  rw [h.prediction_sum,h.prediction_sum]
  exact (((Turn.small (h.omit_outer hk hl hw hr)).chain hp hk).chain
    (Turn.small (h.omit_outer hk hl' hw' hc).reverse) hk).relax (by omega)

theorem Image.turn (h : Image p (table q hq (box N)) (terminal b))
    (hk : 0 < k) (hf : Moment p k (P.err i)
      (fun x => Balance.expect p (terminal b) F x - Balance.expect p (terminal b) G x)) :
    Turn P hh hq k N i (predictor p b hq F - predictor p b hq G) := by
  rw [← h.prediction_sub]
  apply Turn.small
  exact h.prediction_bound hk (by rw [funext (expect_sub p (terminal b) F G)]; exact hf)

theorem Image.turn_direct (h : Image p (table q hq (box N)) (terminal b))
    (hk : 0 < k) (hf : Moment p k (P.err i) (fun x => F x - G x)) :
    Turn P hh hq k N i (predictor p b hq F - predictor p b hq G) := by
  rw [← h.prediction_sub]
  exact Turn.small (h.prediction hk hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
