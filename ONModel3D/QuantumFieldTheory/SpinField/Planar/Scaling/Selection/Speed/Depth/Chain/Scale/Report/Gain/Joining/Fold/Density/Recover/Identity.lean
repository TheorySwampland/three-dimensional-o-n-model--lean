module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Recover.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Recover.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Error
import Mathlib.Tactic.Ring

/-! The discrepancy between the derivative residual and the signed defect is exactly one dual row applied to the lifted cylinder. The insertion sums cancel at the same coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Recover

open Filter Finset Reference Actual Actual.Ancestor
open PowerSeries (coeff)
open WordJet (Direction)
open Meet.Reading (project positive)
open Recovery.Letter (Word)
open Actual.Jet (Laws)
open Actual.Ancestor.Advance (panel_read)
open Chain.Scale.Report.Gain.Carrier.Balance (crop move_inside)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {q : ℕ → ℕ → Letters A} {κ : ℝ} {S : ℕ → ℕ} {n H N j k : ℕ} {E : Finset Site}
    (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (F T : Laws A X S)
    (s : ℕ) (x : X) (i : ℕ)
local notation "read" => panel_read hκ hq F s x i
local notation "C₀" => PowerSeries.C

variable {p : Letters A} {u : Row (Test.tests A) X}
    (Q : Meet.Reading.Sample (Test.tests A) p)
    (hd : Lag.Panel.Displays u (Jet.row (fun _ => i) F s) (k+1))

local notation "U" => Lag.Panel.localWords Q.law u

open Actual.Update.Power (Form)
open Potential.Perturb (differential)
variable [FiniteDimensional ℝ X]

set_option maxHeartbeats 1300000 in
include hd in
theorem identity (he : p = q s i) (hz : ∀ d < k, F s x d i 1 = 0)
    (hF : Form (k+1) (fun a => F s a k i))
    (hs : E ⊆ box n) (hn : n ≤ H) (hN : N+j^2 ≤ H) (hH : H ≤ S s)
    (f : (↥E → A) → ℝ) (v : X → X → Word A (j^2) → Direction) (y : X) :
    coeff k (error U 0 j v x y (box N) f) -
      coeff k (Terminal.defect hκ hq F T s x i hn hH
        (fun a => C₀ (f (project hs a))) (Spread.packet hN (v x y))) =
      (differential F y s x k i - T s x k i) (Reverse.lift (hn.trans hH) (f ∘ project hs)) := by
  rw [error_apply,map_sub,Terminal.defect,map_sub,LinearMap.sub_apply,
    tangent_value F s x i Q hd hF hs (hn.trans hH),signed_value,
    sum hκ hq F s x i Q hd he hz hs hn hN hH]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Recover
end
