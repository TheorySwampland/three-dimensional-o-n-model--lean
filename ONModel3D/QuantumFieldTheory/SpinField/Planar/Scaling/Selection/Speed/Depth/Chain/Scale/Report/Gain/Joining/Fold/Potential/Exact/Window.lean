module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Inset.Into
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical.Mean

/-! Restrict the centered linear equations on a logarithmic interval to the actual chain without changing the fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact

open Selection.Speed.Depth.Radial.Magnetic.Actual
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
open scoped Classical RealInnerProductSpace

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
open Actual.Stream (dual)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Spans Step Start Inputs)
open Residual (reach_pos)
open scoped Topology

variable {g : Filter ℕ} {Z : ℕ → Letters A} {L : ℕ} {a t : ℕ → ℕ}
    {G : ∀ s : Time, Reverse.Row A (S s.1)} {U : Time → Layers A}
    {b c d e : ℝ} {u v f M : ℕ}

open Actual.Inset (pos next_pos next_row)
open Actual.Physical (Centered)

structure Point (β : Group3 →* Equiv.Perm A) (hc : Meet.Mixing.Interior K)
    (hκ : 0 < κ) (y : ℕ → ℝ) (hq : ∀ i, Lower (q i) κ)
    (hh : ∀ i, Homogeneous (q i)) (S : ℕ → ℕ) (U : Time → Layers A)
    (G : ∀ s : Time, Reverse.Row A (S s.1)) (k M f : ℕ) (d c : ℝ) (s : Time) : Prop where
  symmetric : Symmetric β (q s)
  invariant : Invariant β (U s)
  centered : Centered (summed (q s) (U s))
  field : Decays (q s) (2*M) d 1 (U s)
  forward : ∀ ht : K.push (q s) = q (after s),
    Source.Bound (q (after s)) M c (y s.1^2) (Stream.fieldError hh hκ hq U s ht)
  row : Cost (q s) k f (y s.1)⁻¹ (G s)
  backward : Cost (q s) k f (y s.1^((3:ℝ)/2)) (Stream.rowError hc hκ hq (S := S) U G s)

def Window (β : Group3 →* Equiv.Perm A) (hc : Meet.Mixing.Interior K)
    (hκ : 0 < κ) (l : Filter ℕ) (y : ℕ → ℝ) (hq : ∀ i, Lower (q i) κ)
    (hh : ∀ i, Homogeneous (q i)) (S : ℕ → ℕ) (U : Time → Layers A)
    (G : ∀ s : Time, Reverse.Row A (S s.1)) (k M : ℕ) (B : ℝ) : Prop :=
  ∃ f ≥ 4, ∃ d > (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ s in slice l y B,
    Point β hc hκ y hq hh S U G k M f d c s

variable {s r₀ : ℕ} {P : ℕ → Letters A}
    (he : ∀ i ≤ 3*r₀+1, q (pos r₀ s i) = P i)
    (ht : ∀ i ≤ 3*r₀+1, Point β hc hκ y hq hh S U G k M f d c (pos r₀ s i))

include he ht

theorem inputs {N₀ : ℕ} (hM : M = (N₀+1)*(2*k))
    (hr : Respects β K) (hk : 1 ≤ k) (hd : 0 < d) (hc' : 0 < c)
    (hy : y s^2 + y s^2 ≤ y s^((15:ℝ)/8)) :
    Inputs β K P (fun i => U (pos r₀ s i)) k N₀ (3*r₀+1)
      (min d c) (min d c) (1+1) 0 (y s) := by
  subst M
  have hM : 2*k ≤ (N₀+1)*(2*k) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  refine Chain.Scale.Report.Gain.Carrier.Spin.Drive.inputs ?_ ?_ hy le_rfl
  · rw [← he 0 (by omega)]
    have h := ht 0 (by omega)
    exact Residual.start (by omega) hd h.field h.invariant
  intro i hi
  rw [← he _ hi.le,← he (i+1) hi,← next_pos]
  have h := ht i hi.le
  have h' := ht (i+1) hi
  rw [← next_pos] at h'
  exact step hM hk hd hc' hr h.symmetric h'.symmetric (positive (hq _) hκ)
    (positive (hq _) hκ) h.field h'.field h.invariant h'.invariant (fun _ hp => h.forward hp)

set_option maxHeartbeats 1200000 in
theorem error (hP : ∀ i, Lower (P i) κ) (i : ℕ) (hi : i < 2*r₀) :
    Cost (P i) k f (1*y s^((3:ℝ)/2)) (Actual.Interior.defect (s := S s) hc hκ hP
      (fun j => G (pos r₀ s j)) (fun j => U (pos r₀ s j)) i) := by
  have h₀ := (ht i (by omega)).backward
  rw [Stream.rowError,Stream.pair,next_row (S := S) G] at h₀
  rw [one_mul]
  erw [Polynomial.local_defect]
  exact Inset.transport (hq _) (hP i) (he _ (by omega)) h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact
end
