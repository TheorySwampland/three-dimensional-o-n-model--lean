module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Trial

/-! Use the prescribed direction for the two components of a tight trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor

open Filter Finset Reference Asymptotics
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Residual (slice slot after Inside Budget)
open Jet (Fields Laws Series Solvers)
open Word.Arm (Sampling)
open Update.Power (Pair)
open scoped Classical

local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m N n : ℕ} {K : Channel (width m) A}
    {κ r : ℝ} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {β : Group3 →* Equiv.Perm A} {g l : Filter ℕ} {y : ℕ → ℝ}
    {R S j : ℕ → ℕ} {p q : Time → Letters A} {Z : ℕ → ℕ → Letters A}
    {D : Detector A X} {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}
    {hz : ∀ s i, Lower (Z s i) κ} {hh : ∀ s i, Homogeneous (Z s i)}
    {u : ∀ n, Sampling X (n+1)} {w : Solvers Z S X}
    {Y : Fields X Z} {F : Laws A X S} {x : ℕ → X}
    {hq : ∀ s, Lower (q s) κ} {hq' : ∀ s, Homogeneous (q s)}


open Placement (field row force pair_eq transfer nonlinear_eq move_bound eq_defect)
open MeasureTheory

variable (h : Position l g y R j q Z x)
    (z : Jet.Series g R β hc hκ hz hh D hN hs u w r Y F)

local notation "H" => field hκ hz Y R j y x n
local notation "G" => row F R j y x n
local notation "U" => force hc hκ hz Y F R j y x n
local notation "S₁" => S ∘ j


include h z

set_option maxHeartbeats 1600000 in
theorem attach [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}
    (hr : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in g, ∀ i < 2*R s, Update.Ring.Step ν hc (Z s i) (Z s (i+1)) η)
    (hq : ∀ s, Lower (q s) κ) (hq' : ∀ s, Homogeneous (q s)) (hn : 0 < n) :
    Trial hc β hκ l y hq hq' S₁ H G U n ∧ Trial.Tight hc hκ l y hq S₁ H G U n := by
  have hh : Trial.Tight hc hκ l y hq S₁ H G U n := high h z hr ht hq
  exact ⟨⟨small h z n,hh.lower h.scale,converges h z,(fun B _ => symmetric h z B),
    forward h z hq hq' hn,reverse h z hq⟩,hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor
end
