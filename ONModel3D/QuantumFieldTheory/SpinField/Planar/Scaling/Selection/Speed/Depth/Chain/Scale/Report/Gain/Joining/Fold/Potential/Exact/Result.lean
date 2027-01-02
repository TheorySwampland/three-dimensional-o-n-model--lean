module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Increase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Pair
import Mathlib.Tactic.Positivity

/-! Recover the full field difference of two physical signed evolutions from their high precision agreement modulo translations. -/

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

open Actual.Overlap (Setting Stable)
open Actual.Update (average)
open Actual.Update.Dual (reading reading_apply)
open Actual.Update.Clip (order scale_cost)
open Actual.Update.Ring (input)
open Actual.Polynomial (charge)
open Chain.Scale.Report.Gain.Carrier.Tier (zero_decays)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)

open Actual.Physical (Centered)
open Actual.Stream (fieldError scaled)
open Chain.Scale.Report.Gain.Carrier (summed_scale)
open Actual.Update.Ring (Step)
open Chain.Scale.Report.Gain.Carrier.Tier (constant_shifts)

open Critical NonGaussian
open Selection.Letter.Packet.Field (Model)
open Actual.Inset (RouteTo)
open Chain.Scale.Report.Gain.Carrier (canon)

variable {Q : FieldLaw 2} {Δ : ℝ} {w : Model Q Δ m A}

variable {W : Time → Layers A} {N₀ : ℕ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem comparison [l.NeBot] [CompleteSpace X]
    (hν : IsFreeBoundaryState betaChi ν) (hε : ε ≤ cutoff hν)
    (P : Physical.System ν w g Z D ε L)
    (route : RouteTo ν w.interior κ ε (level hν) g Z l (square y) q S)
    (h : Setting ν δ w.interior w.U.letter l y q S)
    (hr : Stable ν δ) (hp : Update.Ring.Physical ν δ) (he : Screen ν δ)
    (hl : Lower w.q κ) (ho : (0:Site) ∉ w.K.cell) (hm : 0 < m) (hs : ∀ s, P.N ≤ S s)
    (hH : Local l y q 6 H) (hW : Local l y q 6 W)
    (hU : Local l y q 6 U) (hV : Local l y q 6 V)
    (hu : Normal w.U.letter hκ l y hq U) (hv : Normal w.U.letter hκ l y hq V)
    (h₁ : Evolves w.interior hκ l y hq hh N₀ j H U)
    (h₂ : Evolves w.interior hκ l y hq hh N₀ j W V)
    (hP : Paired l y hh j H W) (ht : Paired l y hh j U V)
    (hj : n+6 ≤ j) : Local l y q n (U-V) := by
  refine iterate hν hε P route h hr hp hl ho hm hs (hu.sub hv hU hV)
    (hU.difference hV h.positive) (ht.modulo hU hV) ?_ hj
  intro i hi hΔ
  exact evolve h hr he hH hW (hU.lower h.positive (Nat.zero_le _))
    (hV.lower h.positive (Nat.zero_le _)) h₁ h₂ hP (by omega) hΔ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact
end
