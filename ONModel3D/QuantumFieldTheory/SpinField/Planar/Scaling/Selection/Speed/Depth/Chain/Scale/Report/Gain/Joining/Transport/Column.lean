module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Box
import Mathlib.Tactic.Positivity

/-! One choice of centered finite columns works for all the subsequent observation radii. -/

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

def clipped (hp : ∀ i, Trace.Strict (μ i)) (q : Letters A) (b D : ℝ)
    (V : ∀ i, Hilbert (μ i)) (i : ℕ) : Word A (radius D i) → ℝ :=
  column q (hp i) (radius D i) (level b i) (V i)

def target (hp : ∀ i, Trace.Strict (μ i)) (q : Letters A) (b D : ℝ)
    (V : ∀ i, Hilbert (μ i)) (i : ℕ) : Hilbert q :=
  (Hilbert.tests q).expand (box (radius D i)) (clipped hp q b D V i)

theorem clipped_bound (hp : ∀ i, Trace.Strict (μ i)) (q : Letters A) (hb : 1 < b)
    (D : ℝ) (V : ∀ i, Hilbert (μ i)) (i : ℕ) (y : Word A (radius D i)) :
    |clipped hp q b D V i y| ≤ 2*level b i :=
  column_bound _ _ _ (level_pos (zero_lt_one.trans hb) _).le _ _

theorem target_center (hp : ∀ i, Trace.Strict (μ i)) (hq : Trace.Strict q)
    (b D : ℝ) (V : ∀ i, Hilbert (μ i)) (i : ℕ) :
    (Hilbert.sample q hq).law (target hp q b D V i) = 0 :=
  column_center hq (hp i) _ _ _

def Accurate (hp : ∀ i, Trace.Strict (μ i)) (q : Letters A) (b D : ℝ)
    (V : ∀ i, Hilbert (μ i)) (k : ℕ) (L : ℝ) : Prop :=
  ∀ i, NormLE (μ i) k (L*rate b 12 i) (V i -
    (Hilbert.tests (μ i)).expand (box (radius D i)) (clipped hp q b D V i))

variable {E : ℝ}

def allowance (d C E : ℝ) := C*(1-exp (-d))⁻¹+2*C^2+E

theorem allowance_pos (hd : 0 < d) (hC : 0 ≤ C) (hE : 0 < E) : 0 < allowance d C E := by
  have hi := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))
  unfold allowance
  positivity

theorem accurate (h : ∀ i, Near (table (μ i) (hp i) (box (radius D i)))
      (table q hq (box (radius D i))) (E*rate b M i))
    (hb : 1 < b) (hk : 2 ≤ k) (hm : 32 ≤ M) (hd : 0 < d) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hD : 0 ≤ D) (hdD : 15*log b ≤ d*D) (hv : ∀ i, Slim (hp i) (2*k) d (C*(b^3)^i) (V i))
    (hz : ∀ i, (Hilbert.sample (μ i) (hp i)).law (V i) = 0) :
    Accurate hp q b D V k (allowance d C E) := by
  intro i
  have hu := truncation_bound hk hd (level_pos (zero_lt_one.trans hb) i)
    (mul_nonneg hE (rate_pos (zero_lt_one.trans hb) M i).le) (h i) (hv i) (hz i)
  exact hu.mono (truncation_scale hb.le hd hD hdD hC hE hm i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport
end
