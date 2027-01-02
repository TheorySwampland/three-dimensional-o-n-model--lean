module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Change.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Marked

/-! Specialize the single transferred candidate to a bounded reverse cylinder or to an uncentered marked column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Change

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

open Chain.Scale.Report.Gain.Carrier.Balance (PosteriorExpansion display Moment)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier (sharpen)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Update.Clip (order reach)
open Critical.Cut (box_subset)
open Scope (Panel)
open Meet.Taylor (table)

variable {I : Type} {t : Filter I} {σ : I → Time} {s R : I → ℕ}
    {e b : ℝ} {d L J M u : ℕ} {A₀ U : Time → Layers A}

variable (h : Stream.Data ν δ hc β r μ hκ l y hp hq hh V D hN hs)

open Actual.Whitney.Common (Holds)
open Update (central posterior)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold

variable {i : Time} {H₀ P₀ W : Layers A} {r₀ s₀ : ℕ}

omit [Nonempty A] in
theorem Available.cylinder {hw : s₀ ≤ N}
    (av : Available hc hκ hp hq d k n r₀ hw e B i H₀ P₀)
    (hB : 0 ≤ B) (hr : r₀ ≤ s₀) {f : Reverse.Test A r₀} (hf : ∀ x, |f x| ≤ 1) :
    Holds (positive (hp (after i)) hκ) (positive (hq (after i)) hκ)
      hw k (Finite.limit d) (B^n)
      (∑ j ∈ range (d+1), posterior hc (positive (hp i) hκ) s₀ j P₀ (Reverse.lift hr f))
      (∑ j ∈ range (d+1), posterior hc (positive (hq i) hκ) s₀ j
        (H₀ + sharpen (p i) (q i) P₀) (Reverse.lift hr f)) :=
  av (Common.cylinder _ _ m _ hr hf (pow_nonneg hB _))

omit [Nonempty A] in
theorem Available.marked {hw : s₀ ≤ N}
    (av : Available hc hκ hp hq d k n r₀ hw e B i H₀ P₀)
    (hv : Common.Observation (s := s₀) (m := m)
      (positive (hp i) hκ) (positive (hq i) hκ) r₀ (order d k) e (B^(n+1))
      (central m s₀ W) (central m s₀ (sharpen (p i) (q i) W))) :
    Holds (positive (hp (after i)) hκ) (positive (hq (after i)) hκ)
      hw k (Finite.limit d) (B^n)
      (∑ j ∈ range (d+1), Potential.mixed hc (positive (hp i) hκ) s₀ j P₀ W)
      (∑ j ∈ range (d+1), Potential.mixed hc (positive (hq i) hκ) s₀ j
        (H₀ + sharpen (p i) (q i) P₀) (sharpen (p i) (q i) W)) :=
  av hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Change
end
