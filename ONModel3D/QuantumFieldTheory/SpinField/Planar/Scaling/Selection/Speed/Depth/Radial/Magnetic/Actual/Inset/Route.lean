module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Ticket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Geometry.Inset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical.System

/-! Recenter at the left endpoint of each shorter interval of the
single physical trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Inset

open Filter Finset Reference MeasureTheory
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects average Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Adjacent ValidStep)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Relative (variation)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Update (Layers Invariant)
open Residual (slice after Rep)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A} {r : Route A (Word A m)}
    {μ : Schedule} {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l : Filter ℕ} {y : ℕ → ℝ} {S : ℕ → ℕ}
    {p q : Time → Letters A} {hp : ∀ i, Lower (p i) κ} {hq : ∀ i, Lower (q i) κ}
    {hh : ∀ i, Homogeneous (q i)} {V : Time → Layers A} {N : ℕ} {D : Detector A X}
    {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}

open Residual (scale_slice on_slice time_limit absorb_nat)
open Reverse (Cost)

variable {H : Time → Layers A} {F : ∀ s : Time, Reverse.Row A (S s.1)}
    {T : ∀ s : Time, Update.Power.Pair A (S s.1)} {k j n : ℕ} {B : ℝ}

open Meet (depth)
open Actual.Stream (Ready Ticket dual)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Spans Step Start Inputs)
open Residual (reach_pos)
open scoped Topology

variable {g : Filter ℕ} {Z : ℕ → Letters A} {L : ℕ} {a t : ℕ → ℕ}
    {G : ∀ s : Time, Reverse.Row A (S s.1)} {U : Time → Layers A}
    {b c d e : ℝ} {u v f M : ℕ}

def pos (t s i : ℕ) : Time := (s,(i:ℤ)-t)

structure RouteTo (ν : ProbabilityMeasure Ω) (hc : Meet.Mixing.Interior K)
    (κ ε : ℝ) (L : ℕ) (g : Filter ℕ) (Z : ℕ → Letters A) (l : Filter ℕ)
    (y : ℕ → ℝ) (q : Time → Letters A) (S : ℕ → ℕ) : Prop where
  lower : ∀ i, Lower (Z i) κ
  homogeneous : ∀ i, Homogeneous (Z i)
  enter : ∀ T : ℕ,
    let t := depth y T
    ∃ a : ℕ → ℕ, Spans g l a t ∧
      Interior.Windows l ν hc (fun s => chain Z (a s)) κ ε L t ∧
      ∀ᶠ s in l, Real.exp (t s) ≤ 1+(S s:ℝ) ∧
        ∀ i ≤ 3*t s+1, q (pos (t s) s i) = chain Z (a s) i

theorem center_pos (t s : ℕ) : pos t s t = (s,0) := by simp [pos]

theorem next_pos (t s i : ℕ) : after (pos t s i) = pos t s (i+1) := by
  apply Prod.ext
  · rfl
  change (i:ℤ) - t + 1 = ((i+1:ℕ):ℤ) - t
  omega

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
theorem next_row (G : ∀ s : Time, Reverse.Row A (S s.1)) (t s i : ℕ) :
    G (after (pos t s i)) = G (pos t s (i+1)) := by
  change G (s,(i:ℤ)-t+1) = G (s,((i+1:ℕ):ℤ)-t)
  rw [show (i:ℤ) - t + 1 = ((i+1:ℕ):ℤ) - t by omega]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Inset
end
