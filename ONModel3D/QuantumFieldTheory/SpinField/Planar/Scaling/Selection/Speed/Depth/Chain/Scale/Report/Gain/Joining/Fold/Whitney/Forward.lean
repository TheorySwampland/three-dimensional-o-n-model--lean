module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Detector
import Mathlib.Tactic.Abel

/-! Apply the site detector pulled back through the channel. The constant component is the true gap at the following layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Filter Finset Asymptotics Reference
open Meet (PositiveScale window depth)
open Meet.Reading (positive)
open Actual.Reverse (lift)
open Actual.Window (evaluate)
open Actual.Overlap (readout)
open Actual.Update (average)
open Actual.Residual (unitScale)
open Chain.Scale.Report (layers)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l g : Filter ℕ} {w : ℕ → ℝ} {κ : ℝ} {D : Detector A X}
    {Z : ℕ → Letters A} {hκ : 0 < κ} {hz : ∀ s, Lower (Z s) κ}
    {G : ℕ → Actual.Row (Actual.Test.tests A) X}
    {s t k n N r B : ℕ} {x : X}

def step (G : ℕ → Actual.Row (Actual.Test.tests A) X) (D : Detector A X)
    (t k : ℕ) (x : X) :=
  ((G t).forward D).partialSum (k+1) x

theorem Local.forward (h : Local l w hκ hz D G)
    (hw : PositiveScale l w) {b : ℕ} (K : Channel b A) (B N : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ s in l, ∀ i : ℤ,
      (i.natAbs:ℝ) ≤ B*window w s → ∀ x, ‖x‖ ≤ radius w s →
      K.push (layers Z s i) = layers Z s (i+1) →
      K.push (layers Z (s+1) i) = layers Z (s+1) (i+1) →
      let t := move i s
      let u := move i (s+1)
      let g := gapAt D Z (move (i+1) s) (move (i+1) (s+1))
      ‖step G (D.pull K) t k (gapAt D Z t u+x) - (g+step G (D.pull K) u k x)‖ ≤ w s^N := by
  filter_upwards [h.operator hw (D.pull K) B N] with k hk
  filter_upwards [hk] with s hs i hi x hx h₁ h₂
  have he := hs i hi x hx
  dsimp only at he ⊢
  rw [local_detector,local_detector,Detector.read_pull,Detector.read_pull] at he
  unfold layers at h₁ h₂
  rw [h₁,h₂] at he
  unfold step gapAt
  refine le_trans (le_of_eq (congrArg norm ?_)) he
  unfold gapAt
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
