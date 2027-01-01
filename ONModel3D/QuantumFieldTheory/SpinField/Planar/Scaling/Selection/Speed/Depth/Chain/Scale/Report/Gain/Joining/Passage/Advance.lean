module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Against

/-! The moving comparison tests the next level on the very same
trajectory, with no change in scale or choice of detector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage

open Filter Finset Reference
open Recovery.Letter (Word)
open Carrier.Contact (Words)
open scoped Topology Classical

open Carrier
open Carrier.Tier (Route)
open Carrier.Balance (Schedule)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open MeasureTheory NonGaussian
open Carrier.Spin.Drive (Backing Exchange Builds)
open Carrier.Tier (Respects)
open Gain.Interior (Available)
open Reflect.Actual (Answers Outcome)
open Reflect.Window (Standing)
open Selection.Meet (PositiveScale)

open Carrier.Spin.Drive (Responds)
variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {η κ δ : ℝ} {hκ : 0 < κ} {l₀ : Filter ℕ} {w : ℕ → ℝ}
    {β : Group3 →* Equiv.Perm A} {μ : Schedule} {r : Route A (Word A m)}
    {q : ℕ → Letters A} {g : ℕ → ∀ j, Word A j → ℝ}
    {E : Detector A X} {v : Letters A} {ν : ProbabilityMeasure (SpinConfiguration 2)}

def Advances (K : Channel (width m) A) (v : Letters A) (l₀ : Filter ℕ)
    (w : ℕ → ℝ) (q : ℕ → Letters A) (E : Detector A X)
    (β : Group3 →* Equiv.Perm A) (g : ℕ → ∀ j, Word A j → ℝ) : Prop :=
  ∀ {l : Filter ℕ} {n : ℕ} {a : ℝ}, l ≤ l₀ → 0 < n → 0 < a → Lower v a →
    Report.Track l w K v (fun i => Report.layers q (i+1)) a →
    Report.Track l w K v (Report.layers q) a →
    MeasuredPair β l w n E (fun i => Report.layers q (i+1))
      (fun i => Spin.Drive.spreadLayers g (i+1)) q g

theorem advances (h : Responds K v β hκ μ r l₀ w q g E)
    (hb : Backing β ν hc hκ δ μ r l₀ q g) (ha : Answers K β r κ l₀ q g)
    (hw : PositiveScale l₀ w) (hr : Reserve l₀ w) (ht : l₀ ≤ atTop) :
    Advances K v l₀ w q E β g := by
  intro l n a hl hn h₀ hv hp hq
  obtain ⟨hi,he⟩ := h hl hn h₀ hv hp hq (hb.moving hw hr hl ht 1)
  exact ⟨⟨hi,(ha hw hr hl n).1 he⟩,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
