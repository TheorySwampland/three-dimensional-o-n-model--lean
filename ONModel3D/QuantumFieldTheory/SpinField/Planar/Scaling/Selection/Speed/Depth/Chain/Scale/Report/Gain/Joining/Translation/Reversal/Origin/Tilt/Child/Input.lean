module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Partial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Condition

/-! Pin the original child words of the trial, before applying the final letter channel. Both readings use the same exposed table and the same set of activated sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Child

open Finset
open Translation (Tilt)
open Precision.Chart (exposed)
open Recovery.Letter (Word)
open Shield.Frontier.Letter.Activation.Record (forgetWord)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {m : ℕ} {S : Finset Site}
    (T : Tilt (Word A m)) (t : ℝ) (p : ↥S → Word A m)

def symbol (x : ↥T.zone → Word A m) : ℝ := if forgetWord T S x = p then 1 else 0

def marked (U : Finset Site) :=
  Mask.read (Mask.factor T t T.zone) (fun x => exposed T t T.zone x * symbol T p x)
    (Mask.visible T.zone U)

def unmarked (U : Finset Site) :=
  Mask.read (Mask.factor T t T.zone) (exposed T t T.zone) (Mask.visible T.zone U)

omit [Fintype A] [MeasurableSingletonClass A] in
theorem symbol_bound (x : ↥T.zone → Word A m) : |symbol T p x| ≤ 1 := by
  unfold symbol
  split <;> simp

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem visible : Mask.visible T.zone T.zone = univ := by
  ext i
  simp only [Mask.mem_visible,i.property,mem_univ]

theorem unmarked_full (h : Translation.Positive T t) :
    unmarked T t T.zone = (T.partition t).re := by
  rw [unmarked,visible]
  exact Mask.full h _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Child
end
