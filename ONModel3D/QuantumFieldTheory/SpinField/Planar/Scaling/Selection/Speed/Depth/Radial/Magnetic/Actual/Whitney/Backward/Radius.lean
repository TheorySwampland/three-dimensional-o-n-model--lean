module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Scope.Upgrade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Scope.Panel
import Mathlib.Tactic.Positivity

/-! Choose two nested radii on the common test filter. Both are larger than any logarithmic length and fit the original panel. -/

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

def size (w : I → ℝ) (d : ℕ) := Scope.size (w ∘ Prod.fst) Prod.snd (Update.Clip.reach d+1)

theorem panel (hy : PositiveScale l w) (d : ℕ) :
    Panel (Scope.tests hy) (w ∘ Prod.fst) (size w d) :=
  Scope.panel (Scope.positive hy) (Scope.slow hy) _

theorem room (w : I → ℝ) (d : ℕ) (i : I × ℕ) :
    i.2 ≤ size w d i ∧ Update.Clip.reach d*i.2 ≤ size w d i := by
  simp only [size,Scope.size,add_mul,one_mul]
  omega

theorem inside (hy : PositiveScale l w)
    (hS : ∀ᶠ i in l, w i^(-(1:ℝ)) ≤ (R i:ℝ))
    {N : I × ℕ → ℕ} (hN : Panel (Scope.tests hy) (w ∘ Prod.fst) N) :
    ∀ᶠ i in Scope.tests hy, N i ≤ R i.1 := by
  filter_upwards [Scope.slow_le (Scope.positive hy) hN.slow one_pos,
    (Scope.visit hy).eventually hS] with i hi hu
  exact Nat.cast_le (α := ℝ) |>.mp (hi.trans hu)

theorem absorb (hy : PositiveScale l w) (hr : Slow l w (fun i => (R i:ℝ))) (hs : Panel l w M)
    (a b c n : ℕ) (C : ℝ) :
    ∀ᶠ i in l, 2*(loss a b c (R i) (M i) C*w i^(n+1)) ≤ w i^n := by
  have ht := slow_add (slow_const hy 1) hr
  have hv := slow_add (slow_add (slow_const hy 2) (slow_pow hy ht b)) (slow_pow hy ht c)
  have hu := slow_add hv (slow_add (Scope.radius_cost hy hs.slow 4 a)
    (Scope.radius_cost hy hs.slow C b))
  filter_upwards [pay hy ((slow_const hy 2).mul hu) (Nat.lt_succ_self n)] with i hi
  rwa [← mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward
end
