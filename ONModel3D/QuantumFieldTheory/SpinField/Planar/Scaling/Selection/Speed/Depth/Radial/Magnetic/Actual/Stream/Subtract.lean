module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Merge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Cancel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! The exact adjoint equation of the truncation cancels the
polynomial source, leaving the same nonlinear difference as on the
field side. -/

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

open Residual (scale_slice on_slice time_limit absorb_nat)
open Reverse (Cost)

variable {H : Time → Layers A} {F : ∀ s : Time, Reverse.Row A (S s.1)}
    {T : ∀ s : Time, Update.Power.Pair A (S s.1)} {k j n : ℕ} {B : ℝ}
open Residual (rescale next_slice subinterval)
open Chain.Scale.Report.Gain.Carrier.Balance (ApproxShifts)

variable {U : Time → Layers A} {J M a u v i : ℕ} {b d c e : ℝ}

local notation "G" => correction hκ hq p S
local notation "Z" => diff hc hκ hq S j H U G T


theorem subtract_row (h : Data ν δ hc β r μ hκ l y hp hq hh V D hN hs)
    (g : Guess hc β hκ l y p hq hh D hN hs H F T j)
    (hj : n+3 ≤ j) (hi : reverseMoment j ≤ i) (hB : 0 < B)
    (ht : ∀ᶠ s in slice l y B, Cost (q s) i a (2*y s.1^(n+3)) (Z s).2)
    {w : ℕ} {C : ℝ} (hC : 0 < C)
    (he : ∀ᶠ s in slice l y B, Cost (q s) (reverseMoment j) w (C*y s.1^j)
      (rowError hc hκ hq (S := S) (H+U) G s -
        (terms hc hκ hq S j s (pair (S := S) (H+U) G s)).2)) :
    ∀ᶠ s in slice l y B, Cost (q s) i (max w a) (y s.1^2)
      (rowError hc hκ hq (S := S) (scaled y n U) (dual y n S (G-F)) s) := by
  have hy := scale_slice h.positive B
  filter_upwards [ht,he,g.row B hB,hy.pos,hy.zero.eventually_le_const one_pos,
    rescale hy n (C+2)] with s ht he hg hp' hu hq'
  have ha := he.mono (by positivity) hi (le_max_left w a) le_rfl
  have hb := ht.mono (by positivity) le_rfl (le_max_right w a) le_rfl
  have hd := ha.add hb
  let W := (terms hc hκ hq S j s (pair (S := S) (H+U) G s)).2
  change Cost _ _ _ _ (_ - W + (W - (T s).2)) at hd
  rw [sub_add_sub_cancel,← hg,← combine_row] at hd
  rw [scaled_row]
  refine (Update.Clip.scale_cost hd _).mono (by positivity) le_rfl le_rfl ?_
  exact (mul_le_mul_of_nonneg_left (Residual.raise hp' hu n j hj C hC.le)
    (abs_nonneg _)).trans hq'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream
end
