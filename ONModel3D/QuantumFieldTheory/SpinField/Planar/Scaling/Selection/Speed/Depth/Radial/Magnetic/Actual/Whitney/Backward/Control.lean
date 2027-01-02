module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward.Radius
import Mathlib.Tactic.Positivity

/-! The two-sided localization error is smaller than every prescribed power, uniformly in the candidate row and perturbation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward

open Filter Finset Reference UniqueCFT.Report MeasureTheory
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine extract)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open Meet.Taylor (table)
open Reverse (Row Test normAt normAt_bound normAt_nonneg Cost mass mass_nonneg)
open Update (Layers posterior average average_apply)
open Update.Clip (order reach gap)
open Actual.Update.Dual (reading Priced)
open Actual.Update.Ring (input Step Physical)
open Meet (PositiveScale)
open Real (exp)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m d n N S s k a j r : ℕ} {K : Channel (width m) A}
    {D δ η y C B : ℝ} {ν : ProbabilityMeasure Ω}
    {p q z p' : Letters A} {hc : Meet.Mixing.Interior K}
    {hp : ∀ L x, 0 < entries p L x} {hq : ∀ L x, 0 < entries q L x}
    {hp' : ∀ L x, 0 < entries p' L x} {hz : ∀ L x, 0 < entries z L x}
    {P H : Layers A} {F G U V : Reverse.Row A S}

open Scope (Panel pay)
open Meet.Green (Slow)
open Meet.Taylor (slow_add slow_const slow_pow)

variable {I : Type} {l : Filter I} {w : I → ℝ} {R T M : I → ℕ}
    {b c : ℕ}

theorem control (h : Physical ν η)
    (hy : PositiveScale l w) (hT : Panel l w T)
    (m d k a n : ℕ) (hk : 0 < k) (hδ : 0 < δ) :
    ∀ᶠ i in l, ∀ {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ L x, 0 < entries q L x) (_hz : ∀ L x, 0 < entries z L x)
      {S : ℕ} {F G : Reverse.Row A S} {H : Layers A},
      Step ν hc q z η → Decays q (order d k) δ 1 H → Update.Dual.Priced z k a 2 G →
      Close hc hq H d (T i) F G (w i^n) := by
  obtain ⟨c,hc,C,hC,R,hR⟩ := close (A := A) h m d k a hk hδ
  filter_upwards [(hT.top hy).eventually_ge_atTop R,hT.decay hy hc (n+1),
    pay hy (slow_const hy C) (Nat.lt_succ_self n)]
    with i hi hh hu q z K hc hq hz S F G H he hH hG hs t ht ht' f hf
  exact (hR hc hq hz he hH hG _ hi hs t ht ht' f hf).trans
    ((mul_le_mul_of_nonneg_left hh hC).trans hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward
end
