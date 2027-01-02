module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Change.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Common.Compare
import Mathlib.Tactic.Positivity

/-! All moments and losses precede the choices of the decay constants and the rate of growth of the inner panels. -/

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

def need (M d n k : ℕ) := M + Bounds.need (n+1) (order d k)

theorem order_ge (d k : ℕ) (hk : 2 ≤ k) : 2 ≤ order d k := hk.trans (le_max_left ..)

theorem need_ge (M d n k : ℕ) : order d k ≤ need M d n k :=
  (Nat.le_mul_of_pos_left _ (by omega : 0 < n+1+2)).trans
    ((Nat.le_mul_of_pos_left _ two_pos).trans (Nat.le_add_left ..))

theorem slow_time (hy : PositiveScale l y) (ht : Tendsto σ t (slice l y B)) :
    PositiveScale t (fun i => y (σ i).1) :=
  ⟨ht.eventually (scale_slice hy B).pos,(scale_slice hy B).zero.comp ht⟩

include h in
theorem nearby (hB : 0 < B) (ht : Tendsto σ t (slice l y B)) :
    Bounds.Near t (fun i => y (σ i).1) (p ∘ σ) (q ∘ σ) := by
  intro j hj
  obtain ⟨a,ha⟩ := h.near j hj B hB
  exact ⟨a,ht.eventually ha⟩

def Available (hc : Meet.Mixing.Interior K) (hκ : 0 < κ)
    (hp : ∀ i, Lower (p i) κ) (hq : ∀ i, Lower (q i) κ)
    (d k n r : ℕ) {s N : ℕ} (h : s ≤ N) (e y : ℝ)
    (i : Time) (H P : Layers A) : Prop :=
  ∀ {F G : Word A (combine s m) → ℝ},
    Common.Observation (s := s) (m := m) (positive (hp i) hκ) (positive (hq i) hκ)
      r (order d k) e (y^(n+1)) F G →
    Common.Holds (positive (hp (after i)) hκ) (positive (hq (after i)) hκ)
      h k (Finite.limit d) (y^n) (Nest.localValue hc (positive (hp i) hκ) d P F)
      (Nest.localValue hc (positive (hq i) hκ) d (H + sharpen (p i) (q i) P) G)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Change
end
