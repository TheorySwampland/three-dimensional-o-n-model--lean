module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Inset.Route
import Mathlib.Tactic.Positivity

/-! At the center the truncation has the exact detector increment,
so that the divided error inherits the high clipping precision. -/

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

def atCenter (D : Detector A X) (hN : D.sites ⊆ box N) (S : ℕ → ℕ) (hs : ∀ s, N ≤ S s)
    (y : ℕ → ℝ) (G : ∀ s : Time, Reverse.Row A (S s.1)) (n s : ℕ) :=
  ‖Reverse.center D hN (hs s) (dual y n S G (s,0))‖

theorem center (h : Stream.Data ν δ hc β r μ hκ l y hp hq hh V D hN hs)
    (w : Stream.Guess hc β hκ l y p hq hh D hN hs H F T j) (n : ℕ) :
    ∀ᶠ s in l, atCenter D hN S hs y (Stream.correction hκ hq p S - F) n s ≤ y s^2 := by
  filter_upwards [h.positive.pos,h.precision (n+2),w.center] with s hp' ht hc'
  rw [atCenter,dual,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos hp' n)),
    inv_mul_le_iff₀ (pow_pos hp' n),← pow_add,Pi.sub_apply,map_sub,hc']
  exact ht

omit [Nonempty A] [MeasurableSpace A] [BorelSpace A] [TopologicalSpace A] [DiscreteTopology A] in
theorem at_origin (D : Detector A X) (hN : D.sites ⊆ box N) (hs : ∀ s, N ≤ S s)
    (n s t : ℕ) (y : ℕ → ℝ) (G : ∀ s : Time, Reverse.Row A (S s.1)) :
    ‖Reverse.center D hN (hs s) (dual y n S G (pos t s t))‖ = atCenter D hN S hs y G n s := by
  change ‖Reverse.center D hN (hs s) (dual y n S G (s,(t:ℤ)-t))‖ = _
  rw [sub_self]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Inset
end
