module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Representative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Support

/-! Actual data used by both sides of a local comparison. The
potential on an edge may be presented by a different family at its
two ends provided the symmetric variations agree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream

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

def correction (hκ : 0 < κ) (hq : ∀ s, Lower (q s) κ) (p : Time → Letters A)
    (S : ℕ → ℕ) (s : Time) := Ray.clipped (p s) (q s) (positive (hq s) hκ) (S s.1)

def Input (β : Group3 →* Equiv.Perm A) (K : Channel (width m) A)
    (r : Route A (Word A m)) (μ : Schedule) (hκ : 0 < κ)
    (k : ℕ) (d D : ℝ) (p q : Time → Letters A) (V : Time → Layers A) (s : Time) : Prop :=
  ∃ f f' g g',
    Adjacent β K hκ μ r k d D (p s) (p (after s)) f f' ∧
    Adjacent β K hκ μ r k d D (q s) (q (after s)) g g' ∧
    V s = Chain.Scale.Report.Gain.Carrier.Relative.variation (p s) (q s) (average β f) (average β g) ∧
    V (after s) = Chain.Scale.Report.Gain.Carrier.Relative.variation (p (after s)) (q (after s)) (average β f') (average β g')

structure Data (ν : ProbabilityMeasure Ω) (δ : ℝ)
    (hc : Meet.Mixing.Interior K) (β : Group3 →* Equiv.Perm A)
    (r : Route A (Word A m)) (μ : Schedule) (hκ : 0 < κ)
    (l : Filter ℕ) (y : ℕ → ℝ) (hp : ∀ i, Lower (p i) κ)
    (hq : ∀ i, Lower (q i) κ) (hh : ∀ i, Homogeneous (q i))
    (V : Time → Layers A) (D : Detector A X)
    (hN : D.sites ⊆ box N) (hs : ∀ s, N ≤ S s) : Prop where
  positive : PositiveScale l y
  small : κ ≤ 1
  kernel : r.kernel = Meet.Terminal.rule hc 0
  respects : Respects β K
  valid : ∀ B > (0:ℝ), ∀ᶠ s in slice l y B,
    ValidStep ν hc r κ δ (q s) (q (after s))
  edges : ∀ k : ℕ, 1 ≤ k → ∀ B > (0:ℝ),
    ∃ d > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in slice l y B, Input β K r μ hκ k d C p q V s
  near : ∀ k : ℕ, 2 ≤ k → ∀ B > (0:ℝ), ∃ a : ℕ, ∀ᶠ s in slice l y B,
    Chain.Scale.Report.distance k a (p s) (q s) ≤ y s.1
  high : ∀ n : ℕ, ∀ B > (0:ℝ), ∃ a : ℕ, ∀ᶠ s in slice l y B,
    Update.Clip.Contrast (Meet.Reading.positive (hp s) hκ) (Meet.Reading.positive (hq s) hκ) a (y s.1^n)
  panel : ∀ τ > (0:ℝ), ∀ᶠ s in l, y s^(-τ) ≤ (S s:ℝ)
  initial : ∀ k : ℕ, 2 ≤ k → ∀ B > (0:ℝ),
    ∃ c > (0:ℝ), ∃ b > (0:ℝ), ∃ u : ℕ, ∀ᶠ s in slice l y B,
      Rep (hh s) k c (y s.1^8) b (y s.1^(-(u:ℝ))) (summed (q s) (V s))
  low : ∀ B > (0:ℝ), ∃ a : ℕ, ∀ᶠ s in slice l y B,
    Reverse.Cost (q s) 2 a (y s.1^8) (correction hκ hq p S s)
  precision : ∀ n : ℕ, ∀ᶠ s in l,
    ‖Reverse.center D hN (hs s) (correction hκ hq p S (s,0)) -
      (D.read (p (s,0)) - D.read (q (s,0)))‖ ≤ y s^n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream
end
