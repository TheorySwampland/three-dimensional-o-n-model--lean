module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Cost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Record only the actual one-step evolution, its finite price, and
the common estimates of the ordinary segments. The degree of the weight
is not changed on a shorter segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay

open Finset MeasureTheory Reference
open Meet.Reading (positive)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open UniqueCFT.Report (Law)
open scoped Classical
open Real (exp)
open Reverse (Test along along_succ along_lift normAt normAt_nonneg normAt_mono normAt_sub)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m M t i j k r n : ℕ} {K : Channel (width m) A} {κ : ℝ} {q : ℕ → Letters A}
    {a b c B C D U : ℝ}

open NonGaussian
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η ε : ℝ} {L₀ : ℕ}

open PowerSeries WordJet WordJet.Refine WordJet.Shield
open Meet.Taylor (table)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment attach)
open Marginal.Correction (stack reciprocal)
variable {d e s : ℕ} {F : Word A M → Direction} {p : Letters A}
  {hp : ∀ S x, 0 < entries p S x}

open Recovery.Layer.Band.Tree (combine le_combine extract)
variable [Nonempty A] (hc : Meet.Mixing.Interior K) (hκ : 0 < κ)
  (hq : ∀ j, Lower (q j) κ)
  {W : Word A (combine M m) → Direction} {G : ℕ → Word A M → Direction}
  {mode : Bool} {J : ℕ}

variable {V : ℕ → Word A (combine M m) → Direction}

structure Path (V : ℕ → Word A (combine M m) → Direction)
    (G : ℕ → Word A M → Direction) (k r n : ℕ) (mode : Bool) (C c a U D : ℝ) : Prop where
  order : 2 ≤ r
  size : n ≤ M
  cost : 1 ≤ C
  high : 1 ≤ U
  scale : 0 ≤ D
  speed : a ≤ c
  push : ∀ j < n, K.push (q j) = q (j+1)
  unit : ∀ j < n, ∀ x, constantCoeff (V j x) = 1
  weight : ∀ j < n, BoundedJet (law hκ hq j (combine M m)) k (slots k r) U (V j)
  initial : BoundedJet (law hκ hq 0 M) k (slots k r) D (G 0)
  step : ∀ j < n, G (j+1) = move hc hκ hq j (V j) (G j)
  segment : ∀ t ≤ n, ∀ d ≤ k,
    Segment q (Reverse.predict hc hκ hq M) t (level k r d) (2*C) a (output mode (q t) M)

variable {hc hκ hq}

namespace Path

variable (h : Path hc hκ hq V G k r n mode C c a U D)
include h

omit [Nonempty A] in
theorem input (hd : d ≤ k) (hi : i ≤ d) :
    normAt (q 0) (2*level k r d) (layer (G 0) i) ≤ D := by
  have hr := h.order
  have hh : 0 < level k r d := lt_of_lt_of_le (by omega : 0 < r) (level_low ..)
  exact (normAt_mono _ (by have := room k d r; omega : 2*level k r d ≤ slots k r) _).trans
    (coeff_norm (by have := room k d r; omega) h.initial (hi.trans hd))

omit [Nonempty A] in
theorem error_bound (hd : d < k) (hj : j < n)
    (hl : BoundedJet (law hκ hq j M) d (level k r d) B (rest hκ hq j mode (G j))) :
    BoundedJet (law hκ hq (j+1) M) (d+1) (2*level k r (d+1))
      (fee k U * B) (G (j+1) - plain hc hκ hq j (G j)) := by
  have hr := h.order
  have hp := lt_of_lt_of_le (by omega : 0 < r) (level_low k (d+1) r)
  have hu := zero_lt_one.trans_le h.high
  have hb := (show Moment _ _ B _ from hl).nonneg
  have hh := h.weight j hj
  rw [next_level hd] at hl
  rw [h.step j hj]
  refine (step_bound hc hκ hq (by positivity) (h.push j hj) (h.unit j hj)
    (lower hh hd (by positivity) (by have := room k (d+1) r; omega))
    (lower hh hd (by positivity) (room_inv r hd)) hl).mono ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (reciprocal_mono h.high hd) (by positivity : 0 ≤ 2*(U+1))) hb

end Path

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay
end
