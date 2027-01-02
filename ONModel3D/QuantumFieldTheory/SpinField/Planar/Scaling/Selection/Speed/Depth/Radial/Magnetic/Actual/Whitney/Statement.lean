module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Iteration

/-! One change of endpoint for a moving trial. The first two fields feed the ordinary interior iteration, while the last two expose the original physical measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney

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

open Actual.Stream (Data Match Ready)
open Actual.Overlap (Setting Trial Uniform)
variable {hhp : ∀ i, Homogeneous (p i)} {P : Time → Layers A}
    {G Gp : ∀ s : Time, Reverse.Row A (S s.1)}
    {Tp : ∀ s : Time, Update.Power.Pair A (S s.1)}

structure Linked (hc : Meet.Mixing.Interior K) (β : Group3 →* Equiv.Perm A)
    (hκ : 0 < κ) (l : Filter ℕ) (y : ℕ → ℝ)
    (hp : ∀ s, Lower (p s) κ) (hq : ∀ s, Lower (q s) κ)
    (hh : ∀ s, Homogeneous (q s)) (S : ℕ → ℕ)
    (D : Detector A X) (hN : D.sites ⊆ box N) (hs : ∀ s, N ≤ S s)
    (V H : Time → Layers A) (G F Gp : ∀ s : Time, Reverse.Row A (S s.1)) (j : ℕ) : Prop where
  start : ∃ k, Match l y hh S V H G F 4 k
  advance : ∀ n k, 4 ≤ n → 2*n+12 ≤ j → Match l y hh S V H G F n k →
    ∃ i₀ ≥ 2, ∀ i ≥ i₀, ∀ M ≥ 2*i, ∀ B > (0:ℝ),
      Ready β hc hκ l y hq hh S V H (G-F) i M n B
  read : ∀ d : ℕ, ∃ a : ℕ, ∀ᶠ s in l, ∀ n (hn : n ≤ S s) (f : Reverse.Test A n),
    (∀ u, |f u| ≤ 1) →
    |G (s,0) (Reverse.lift hn f) - (Gp (s,0) (Reverse.lift hn f) +
      Update.average (positive (hp (s,0)) hκ) n f - Update.average (positive (hq (s,0)) hκ) n f)| ≤
      y s^d * (1+(n:ℝ))^a
  center : ∀ d : ℕ, ∀ᶠ s in l,
    ‖Reverse.center D hN (hs s) (G (s,0)) -
      (Reverse.center D hN (hs s) (Gp (s,0)) + D.read (p (s,0)) - D.read (q (s,0)))‖ ≤ y s^d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney
end
