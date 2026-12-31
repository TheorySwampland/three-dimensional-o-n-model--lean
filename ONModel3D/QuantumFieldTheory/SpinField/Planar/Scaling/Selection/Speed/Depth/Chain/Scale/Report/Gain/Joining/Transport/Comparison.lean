module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform prediction comparison on every linearly growing family of boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport

open Finset MeasureTheory Reference
open Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Tier (lo Slim)
open Recovery.Letter (Word)
open Real (exp log)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : ℕ → Letters A} {q : Letters A} {hp : ∀ i, Trace.Strict (μ i)} {hq : Trace.Strict q}
    {V : ∀ i, Hilbert (μ i)} {k M : ℕ} {b d D C L R : ℝ}

variable {E : ℝ}

def predictionCost (L E : ℝ) := 2*(L+4*(1+E))

theorem predictionCost_pos (hL : 0 < L) (hE : 0 ≤ E) : 0 < predictionCost L E := by
  unfold predictionCost
  positivity

theorem Accurate.predicted (ha : Accurate hp q b D V k L)
    (h : ∀ i, Near (table (μ i) (hp i) (box (radius R i)))
      (table q hq (box (radius R i))) (E*rate b M i))
    (hb : 1 < b) (hk : 0 < k) (hm : 32*k ≤ M) (hE : 0 ≤ E) (hD : D ≤ R)
    (i r : ℕ) (hr : r ≤ radius R i) :
    Moment (table (μ i) (hp i) (box r)) k (predictionCost L E*rate b 12 i)
      (fun y => reading (hp i) r (V i) y - reading hq r (target hp q b D V i) y) := by
  have hb' := zero_lt_one.trans hb
  have hn : radius D i ≤ radius R i :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_right hD (by positivity))
  have hy := level_pos hb' i
  have he : Near (table (μ i) (hp i) (box (radius R i))) (table q hq (box (radius R i)))
      (((1+E)*rate b 32 i)^k) := Near.mono (h i) (rate_root hb.le hE hk hm i)
  have hf := Near.predict he hk (mul_nonneg (by positivity) (rate_pos hb' 32 i).le)
    (by positivity) (clipped_bound hp q hb D V i) hn hr (ha i)
  refine hf.mono ?_
  have ht : level b i * rate b 32 i ≤ rate b 12 i :=
    gain_rate hb.le (by decide : 20+12 ≤ 32) i
  unfold predictionCost
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1+E)]

theorem Accurate.first (ha : Accurate hp q b D V k L)
    (h : ∀ i, Near (table (μ i) (hp i) (box (radius R i)))
      (table q hq (box (radius R i))) (E*rate b M i))
    (hb : 1 < b) (hk : 0 < k) (hm : 32*k ≤ M) (hL : 0 < L) (hE : 0 ≤ E) (hD : D ≤ R)
    (i r : ℕ) (hr : r ≤ radius R i) :
    Moment (table (μ i) (hp i) (box r)) 1 (predictionCost L E*rate b 2 i)
      (fun y => reading (hp i) r (V i) y - reading hq r (target hp q b D V i) y) := by
  have hF := predictionCost_pos hL hE
  have hf := ha.predicted h hb hk hm hE hD i r hr
  exact (NormLE.word (lp_exponent hk (hf.expand hk)) one_pos (hp i)).mono
    (mul_le_mul_of_nonneg_left (rate_le hb.le (by decide) i) hF.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport
end
