module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Shift the physical time window to its measured center and stop at any shorter positive horizon. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

namespace Advance

open Filter MeasureTheory NonGaussian Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Meet.Reading (positive)
open Meet.Taylor (table)
open Update (Layers)
open Real (exp)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m M t k r J a L : ℕ} {η ε κ B D C c : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {p : ℕ → ℕ → Letters A} {l : Filter ℕ} {R : ℕ → ℕ}

omit [Nonempty A] in
theorem shift_window (h : Interior.Windows l ν hc p κ ε L R) :
    ∀ᶠ s in l, ∀ t ≤ R s, ∀ j < t, Temporal.Realized ν hc (p s (R s+j)) ε L (t-j) := by
  filter_upwards [h] with s hw t ht j hj
  exact (hw (R s+j) (t-j) (by omega)).initial

omit [Nonempty A] in
theorem window_step (h : Interior.Windows l ν hc p κ ε L R) :
    ∀ᶠ s in l, ∀ t ≤ R s, ∀ j < t, K.push (p s (R s+j)) = p s (R s+(j+1)) := by
  filter_upwards [h] with s hw t ht j hj
  exact ((hw (R s) t (by omega)).step j hj).1

end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
