module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Row

/-! Evaluate the two restricted trials as polynomials of the original calibrated rows. Lifting a test through two nested panels is the direct lift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open Filter Finset Reference MeasureTheory Asymptotics
open Meet (PositiveScale window depth)
open Meet.Trajectory (Position)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report (layers gap)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Joining.Passage (ComparisonData)
open Actual.Residual (slice after view atOffset slot unitScale)
open Actual.Inset (RouteTo)
open Actual.Overlap (Setting Wide)
open Actual.Update (Layers)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m n N L : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {r : Route A (Recovery.Letter.Word A m)} {μ : Schedule}
    {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l g : Filter ℕ} {y w : ℕ → ℝ}
    {S S' R a j j' : ℕ → ℕ} {Z : ℕ → Letters A} {v : Letters A}
    {p q : Time → Letters A} {f : ℕ → Layers A} {D : Detector A X} {x : ℕ → X}
open Actual.Overlap (Trial crop)
open Actual.Overlap.Neighbor (reset reset_small)
open Actual.Jet (Laws Fields Solvers)
open Word.Arm (Sampling)
open Actual.Placement (field row)
open Actual.Reverse (center lift)
open Actual.Update.Ring (Physical Step)

variable {Z₀ : ℕ → ℕ → Letters A} {hz : ∀ s t, Lower (Z₀ s t) κ}
    {hh : ∀ s t, Homogeneous (Z₀ s t)} {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}
    {u : ∀ n, Sampling X (n+1)} {b : Solvers Z₀ S X} {ρ : ℝ}
    {Y : Fields X Z₀} {F : Laws A X S}
    {hq : ∀ s, Lower (q s) κ} {hm : ∀ s, Homogeneous (q s)}
    (z : Actual.Jet.Series g R β hc hκ hz hh D hN hs u b ρ Y F)

open Actual.Window (evaluate)
open Actual.Update (average)
open Meet.Reading (positive)
open Actual (measured_rows)

variable [FiniteDimensional ℝ X]
include z

theorem evaluate_trial (t : occurrence l g y R j q Z₀)
    (h : ∀ s, S' s ≤ S (j s)) (h₀ : ∀ s, N ≤ S' s) (x : ℕ → X) (hn : 0 < n)
    (hZ : ∀ s, Lower (Z s) κ) :
    ∀ᶠ s in l, ∀ m (hm : m ≤ S' s) (f : Actual.Reverse.Test A m),
      evaluate m f (localRow hκ hZ (measured_rows (Actual.Jet.row R F)) (j s) n (x s)) =
        average (positive (hZ (j s)) hκ) m f +
          trialRow (S' := S') F R j y x n h (s,0) (lift hm f) := by
  have ht := exact_row z t h h₀ x hn
  unfold occurrence at t
  filter_upwards [ht,t.tends.eventually (Actual.Overlap.central_polynomial z n)]
    with s hs hu m hm f
  rw [local_test,hs.2,← hu]
  apply congrArg (_ + ·)
  change Actual.Reverse.extend _ ((Actual.Test.tests A).expand (box m) f) = _
  rw [Actual.Reverse.extend_apply,Actual.Reverse.crop_local (hm.trans (h s))]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
