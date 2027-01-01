module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Coarse

/-! Joint input for the expansion of the adjacent posterior and
the comparison between a stationary law and the moving one. -/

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

open Carrier.Spin.Drive (ValidStep)

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A} {κ : ℝ}

structure ComparisonData (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hc : Meet.Mixing.Interior K) (β : Group3 →* Equiv.Perm A) (r : Route A (Word A m))
    (v : Letters A) (l : Filter ℕ) (y : ℕ → Letters A) (E : Detector A X)
    (ε δ : ℝ) (hκ : 0 < κ) (μ : Schedule) (w : ℕ → ℝ) (g : ℕ → ∀ j, Word A j → ℝ) : Prop where
  order : l ≤ atTop
  small : κ ≤ 1
  floor : ∀ x b, κ ≤ (K.rule x).mass b
  kernel : r.kernel = Meet.Terminal.rule hc 0
  respects : Respects β K
  valid : ∀ᶠ i in l, ValidStep ν hc r κ δ (y i) (y (i+1))
  available : Available ν hc ε l w (Report.layers y)
  backing : Backing β ν hc hκ δ μ r l y g
  advance : Advances K v l w y E β g
  compare : Compares K v β hκ μ r l w y E g

def Registered (ν : ProbabilityMeasure (SpinConfiguration 2)) (K : Channel (width m) A)
    (β : Group3 →* Equiv.Perm A) (r : Route A (Word A m)) (v : Letters A)
    (l : Filter ℕ) (y : ℕ → Letters A) (E : Detector A X) (ε δ : ℝ) : Prop :=
  ∃ (hc : Meet.Mixing.Interior K) (g : ℕ → ∀ j, Word A j → ℝ),
    ∃ κ₀ > (0:ℝ), ∀ {κ : ℝ} (hκ : 0 < κ), κ ≤ κ₀ →
      ∀ μ : Schedule, ∀ w : ℕ → ℝ, PositiveScale l w → Reserve l w →
        ComparisonData ν hc β r v l y E ε δ hκ μ w g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
