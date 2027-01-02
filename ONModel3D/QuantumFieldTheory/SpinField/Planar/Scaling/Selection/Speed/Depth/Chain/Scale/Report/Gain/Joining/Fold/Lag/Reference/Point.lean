module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Reference
import Mathlib.Tactic.Ring

/-! Read the two marks in the same finite table. Both use the constant and formal normalizations of the original unshifted pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial

open Finset PowerSeries WordJet TreeJet Reference
open Recovery.Letter.Restart.Symmetry (Group3)
open Expense (Marked Same Invariant action)
open scoped Classical

variable {A : Type} {S : Finset Site} {k : ℕ}
    {β : Group3 →* Equiv.Perm A} {mark : Fin 2 → A → ℝ}

def point (mark : Fin 2 → A → ℝ) (u : Direction) (i : Fin 2) (z : ↥S) (a : ↥S → A) :=
  Exchange.Lift.read mark u i (a z)

theorem point_swap (hm : Marked β mark) (u : Direction) (i : Fin 2) (z : ↥S)
    (a : ↥S → A) :
    point mark u i z (action β S (Exchange.Axis.swap i) a) = point mark u 0 z a := by
  have h := hm (Exchange.Axis.swap i) rfl 0 (a z)
  change mark (Equiv.swap 0 i 0) (β (Exchange.Axis.swap i) (a z)) = 1 * _ at h
  rw [Equiv.swap_apply_left,one_mul] at h
  exact congrArg (fun t => C t * u) h

theorem point_bound {H D : ℝ} (hH : 0 ≤ H) (hm : ∀ i v, |mark i v| ≤ H)
    {u : Direction} (hu : testNorm k 1 u ≤ D) (i : Fin 2) (z : ↥S) (a : ↥S → A) :
    testNorm k 1 (point mark u i z a) ≤ H*D :=
  Exchange.Lift.price hm hu hH i (a z)

variable [Fintype A]

theorem raw_pair (Q : Model (↥S → A)) (mark : Fin 2 → A → ℝ)
    (u : Direction) (i : Fin 2) (z w : ↥S) (V : (↥S → A) → Direction) :
    Q.law (point mark u i z * (point mark u i w * V)) =
      Q.law ((C ∘ (fun a => mark i (a z) * mark i (a w))) * V) * (u*u) := by
  rw [← Q.law_mul]
  refine congrArg Q.law (funext fun a => ?_)
  simp only [point,Exchange.Lift.read,Pi.mul_apply,Function.comp_apply,map_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial
end
