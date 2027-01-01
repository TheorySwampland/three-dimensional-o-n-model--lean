module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Inset.Route
import Mathlib.Tactic.Positivity

/-! Restrict the estimates on integer offsets to the finite
hypotheses of the joint sweep. -/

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

section

variable {s r₀ : ℕ} {P : ℕ → Letters A}
    {hP : ∀ i, Lower (P i) κ}
    (he : ∀ i ≤ 3*r₀+1, q (pos r₀ s i) = P i)
    (ht : ∀ i ≤ 3*r₀+1,
      Ticket β hc hκ y hq hh S V H U G k M n f d b c e u v (pos r₀ s i))

include he ht

theorem inputs {N₀ : ℕ} (hM : M = (N₀+1)*(2*k)) (hy : 0 < y s) :
    Inputs β K P (fun i => U (pos r₀ s i)) k N₀ (3*r₀+1)
      (min d c) (min d e) (1+1) (y s^(-(v:ℝ))) (y s) := by
  subst M
  refine Chain.Scale.Report.Gain.Carrier.Spin.Drive.inputs ?_ ?_ le_rfl (Real.rpow_nonneg hy.le _)
  · rw [← he 0 (by omega)]
    exact (ht 0 (by omega)).start
  intro i hi
  rw [← he _ hi.le,← he (i+1) hi]
  have h₀ := (ht i hi.le).step
  rw [next_pos] at h₀
  exact h₀

theorem field (i : ℕ) (hi : i ≤ 3*r₀+1) :
    Decays (P i) (2*k) d 1 (U (pos r₀ s i)) := by
  rw [← he _ hi]
  exact (ht i hi).field

theorem row (i : ℕ) (hi : i ≤ 2*r₀) :
    Cost (P i) k f (y s)⁻¹ (dual y n S G (pos r₀ s i)) := by
  rw [← he _ (by omega)]
  exact (ht i (by omega)).row

omit he ht [Nonempty A] in
theorem transport {p q : Letters A} (hp : Lower p κ) (hq : Lower q κ)
    (ha : p = q) {a : ℕ} {D : ℝ} {W : Reverse.Row A a × Update.Power.Pair A a}
    (h : Cost p k f D (Polynomial.defect hc hκ hp a W)) :
    Cost q k f D (Polynomial.defect hc hκ hq a W) := by
  subst q
  exact h

set_option maxHeartbeats 1200000 in
theorem error (hP : ∀ i, Lower (P i) κ) (i : ℕ) (hi : i < 2*r₀) :
    Cost (P i) k f (1*y s^((3:ℝ)/2)) (Interior.defect (s := S s) hc hκ hP
      (fun j => dual y n S G (pos r₀ s j)) (fun j => U (pos r₀ s j)) i) := by
  have h₀ := (ht i (by omega)).error
  rw [Stream.rowError,Stream.pair,next_row (S := S) (dual y n S G)] at h₀
  rw [one_mul]
  erw [Polynomial.local_defect]
  exact transport (hq _) (hP i) (he _ (by omega)) h₀

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Inset
end
