module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor.Place

/-! Locate both readings at the same relative layer. The detector gap and the measured row use the unaltered shifted visits even near the origin of the time index. -/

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

def now (i : ℕ → ℤ) (s : ℕ) := move (i s) s

def thenAt (i : ℕ → ℤ) (s : ℕ) := move (i s) (s+1)

def smaller (S j j' : ℕ → ℕ) (s : ℕ) := min (S (j s)) (S (j' s))

def occurrence (l g : Filter ℕ) (y : ℕ → ℝ) (R j : ℕ → ℕ)
    (q : Time → Letters A) (Z : ℕ → ℕ → Letters A) :=
  Actual.Overlap.Neighbor.Position l g y R j q Z (fun _ => (0:ℝ))

omit [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
theorem next_view (Z : ℕ → Letters A) (i : ℕ → ℤ) :
    view (fun s => i s+1) (layers Z) = view i (fun s => layers Z (s+1)) := by
  funext s
  apply congrArg Z
  simp only [atOffset,move]
  omega

theorem next_time_eq (i : ℕ → ℤ) : now (fun s => i s+1) = thenAt i := by
  funext s
  simp only [now,thenAt,move]
  omega

local notation "P" => (fun s => layers Z (s+1))
local notation "Q" => layers Z
local notation "α" => Actual.size D (fun s => layers Z (s+1)) (layers Z) w n
local notation "y₀" => unitScale (Actual.size D (fun s => layers Z (s+1)) (layers Z) w n)

variable (h : Actual.Linked l w n K v κ D (fun s => layers Z (s+1)) (layers Z))
    (i : Position l (Actual.size D (fun s => layers Z (s+1)) (layers Z) w n))

include h in
omit [Nonempty A] in
theorem locate (u : Actual.Geometry.Chosen ν hc ε κ L g w Z N R S a)
    (hl : l ≤ g) (hw : PositiveScale g w) :
    occurrence l g y₀ R (now i.val) (view i.val Q) (fun s => chain Z (a s)) := by
  obtain ⟨_,t⟩ := Actual.Bridge.direction h i u hl hw
  exact ⟨t.scale,t.tends,t.room,Eventually.of_forall fun _ => by simp,t.letters⟩

include h in
omit [Nonempty A] in
theorem locate_next (u : Actual.Geometry.Chosen ν hc ε κ L g w Z N R S a)
    (hl : l ≤ g) (hw : PositiveScale g w) :
    occurrence l g y₀ R (thenAt i.val) (view i.val P) (fun s => chain Z (a s)) := by
  rw [← next_time_eq,← next_view]
  exact locate h (i.next h.positive) u hl hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
