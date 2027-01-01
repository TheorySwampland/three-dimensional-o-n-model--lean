module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Compare.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Prepare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Subtract the exact row equation from the updated first trial before rescaling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb.Compare

open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Overlap (Trial Setting Uniform excess)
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

open Actual.Stream
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Residual (subinterval next_slice)

variable {U : Time → Layers A} {G : ∀ s : Time, Reverse.Row A (S s.1)}
    {Z : ∀ s : Time, Update.Power.Pair A (S s.1)}
    {b c d e : ℝ} {u v a M J t : ℕ}
open Chain.Scale.Report.Gain.Carrier.Balance (ApproxShifts NormLE)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
variable {i : ℕ}

theorem row_difference (h : Setting ν δ hc β l y q S) (g : Signed hc β hκ l y hq hh S H F T j)
    {i i' w : ℕ} (hB : 0 < B)
    (ht : ∀ᶠ s in slice l y B, Cost (q s) i a (2*y s.1^(n+3))
      (diff hc hκ hq S j H U G T s).2)
    (he : ∀ᶠ s in slice l y B, Cost (q s) i' w (y s.1^(n+3))
      (excess hc hκ hq S j (H+U) G s)) :
    ∀ᶠ s in slice l y B, Cost (q s) (max i' i) (max w a) (y s.1^2)
      (rowError hc hκ hq (S := S) (scaled y n U) (dual y n S (G-F)) s) := by
  have hy := scale_slice h.positive B
  filter_upwards [ht,he,g.row B hB,hy.pos,Residual.rescale hy n 3] with s ht he hg hp' hq'
  have ha := he.mono (by positivity) (le_max_left _ i) (le_max_left w a) le_rfl
  have hb := ht.mono (by positivity) (le_max_right i' _) (le_max_right w a) le_rfl
  have hd := ha.add hb
  let W := (terms hc hκ hq S j s (pair (S := S) (H+U) G s)).2
  change Cost _ _ _ _ (_ - W + (W - (T s).2)) at hd
  rw [sub_add_sub_cancel,← hg,← combine_row] at hd
  rw [scaled_row]
  refine (Update.Clip.scale_cost hd _).mono (by positivity) le_rfl le_rfl ?_
  rwa [show y s.1^(n+3)+2*y s.1^(n+3)=3*y s.1^(n+3) by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb.Compare
end
