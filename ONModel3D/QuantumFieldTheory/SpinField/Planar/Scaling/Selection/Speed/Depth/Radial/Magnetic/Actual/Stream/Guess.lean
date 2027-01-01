module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Pull

/-! Data of a truncated joint polynomial. A shared order is used
for the true and polynomial nonlinearities. -/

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

open Actual.Polynomial (nonlinear pieces)
open Residual (Budget)
open Update.Clip (length)

def orders (j : ℕ) := length j - 1

theorem orders_ge (j : ℕ) : j ≤ orders j := by unfold orders length; omega

theorem orders_pos (j : ℕ) : 0 < orders j := by unfold orders length; omega

def pair (H : Time → Layers A) (F : ∀ s : Time, Reverse.Row A (S s.1)) (s : Time) :
    Update.Power.Pair A (S s.1) := (H s,F (after s))

def terms (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (S : ℕ → ℕ) (j : ℕ) (s : Time) :=
  pieces (nonlinear hc (positive (hq s) hκ) (positive (hq (after s)) hκ) (S s.1)) (orders j)

def fieldError (hh : ∀ i, Homogeneous (q i)) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (H : Time → Layers A) (s : Time) (ht : K.push (q s) = q (after s)) :=
  summed (q (after s)) (H (after s)) -
    advance (hh s) (positive (hq s) hκ) ht (summed (q s) (H s))

def rowError (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (H : Time → Layers A) (F : ∀ s : Time, Reverse.Row A (S s.1)) (s : Time) :=
  Polynomial.defect hc hκ (hq s) (S s.1) (F s,pair (S := S) H F s)

set_option maxHeartbeats 1500000 in
structure Guess (hc : Meet.Mixing.Interior K) (β : Group3 →* Equiv.Perm A)
    (hκ : 0 < κ) (l : Filter ℕ) (y : ℕ → ℝ) (p : Time → Letters A)
    (hq : ∀ i, Lower (q i) κ) (hh : ∀ i, Homogeneous (q i))
    (D : Detector A X) (hN : D.sites ⊆ box N) (hs : ∀ s, N ≤ S s)
    (H : Time → Layers A) (F : ∀ s : Time, Reverse.Row A (S s.1))
    (T : ∀ s : Time, Update.Power.Pair A (S s.1)) (j : ℕ) : Prop where
  small : ∃ k ≥ (2:ℕ), ∀ B > (0:ℝ),
    Budget (I := Time) (A := A) (slice l y B) (fun s => y s.1) q (q ∘ after) (S := fun s => S s.1)
      (fun s => pair (S := S) H F s) 7 k
  high : ∃ k ≥ (2:ℕ), ∀ B > (0:ℝ),
    Budget (I := Time) (A := A) (slice l y B) (fun s => y s.1) (q ∘ after) q (S := fun s => S s.1)
      (fun s => terms hc hκ hq S j s (pair (S := S) H F s) - T s) j k
  converges : ∀ B > (0:ℝ), ∀ᶠ s in slice l y B,
    HasSum (fun r => (Hilbert.tests (q (after s))).expand (box r) ((T s).1 r))
      (summed (q (after s)) (T s).1)
  symmetric : ∀ B > (0:ℝ), ∀ᶠ s in slice l y B, Invariant β (H s)
  field : ∀ k : ℕ, 2 ≤ k → ∀ B > (0:ℝ), ∃ d > (0:ℝ),
    ∀ᶠ s in slice l y B, ∀ ht : K.push (q s) = q (after s),
      Source.Bound (q (after s)) k d (y s.1^j)
        (fieldError hh hκ hq H s ht - summed (q (after s)) (T s).1)
  row : ∀ B > (0:ℝ), ∀ᶠ s in slice l y B, rowError hc hκ hq (S := S) H F s = (T s).2
  center : ∀ᶠ s in l, Reverse.center D hN (hs s) (F (s,0)) =
    D.read (p (s,0)) - D.read (q (s,0))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream
end
