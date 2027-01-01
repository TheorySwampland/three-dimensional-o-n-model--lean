module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Reading
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Convert the single-degree comparison to the common test
moment and polynomial loss used on the time slice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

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
open Actual.Update (average)
open Actual.Update.Power (update)
open Actual.Update.Clip (order length)
open Actual.Update.Dual (Priced reading reading_apply)
open Actual.Update.Ring (input span)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Real (exp)
variable {i : ℕ}

def fee (a i : ℕ) := a+1+3*i

def Change (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ s, Lower (q s) κ)
    (V H : Time → Layers A) (k a i w s j : ℕ) (p : Time) (y : ℝ) : Prop :=
  ∀ G : Reverse.Row A s, Update.Dual.Priced (q (after p)) k a 1 G →
    Update.Dual.Priced (q p) (order w k) (fee a w) (y^j)
      (reading hc (positive (hq p) hκ) i (V p) G - reading hc (positive (hq p) hκ) i (H p) G)

theorem change (h : Setting ν δ hc β l y q S) (hr : Stable ν δ)
    (hB : 0 < B) (hk : 2 ≤ k) {w : ℕ} (hi : i ≤ w)
    (hd : 0 < d) (hb : 0 < b) (a j : ℕ)
    (hv : ∀ᶠ s in slice l y B, Decays (q s) (order w k) d 1 (V s))
    (hw : ∀ᶠ s in slice l y B, Decays (q s) (order w k) d 1 (H s))
    (hz : ∀ᶠ s in slice l y B, Shifts (hh s) (order w k) b (y s.1^(-(u:ℝ)))
      (summed (q s) (V s)-summed (q s) (H s))) :
    ∀ᶠ s in slice l y B, Change hc hκ hq V H k a i w (S s.1) j s (y s.1) := by
  let c := min d (b/2)
  have hc' := lt_min hd (half_pos hb)
  obtain ⟨ρ,hρ,ht⟩ := hr m i k hk c hc' 1
  have h₁ : input i k ≤ order w k :=
    (le_sup (f := fun i => input i k) (mem_range.mpr (Nat.lt_succ_of_le hi))).trans (le_max_right ..)
  have ht' := time_limit l y B
  filter_upwards [hv,hw,hz,h.step le_rfl B hB,ht'.eventually (h.top.eventually ht),
    ht'.eventually (h.expensive hc' u i),ht'.eventually (h.price (charge m i a 1 ρ) j)]
    with s hv hw hz hs ht hu hp G hG
  have hv' := hv.mono h₁ (min_le_left d (b/2)) le_rfl
  have hw' := hw.mono h₁ (min_le_left d (b/2)) le_rfl
  have he := ht hc (positive (hq s) hκ) (positive (hq (after s)) hκ) hs.1 hv' hw'
    (hz.mono h₁ (by linarith only [min_le_right d (b/2)]) hu)
  have hg := read_near (hh s) hs.1.push hk hc' zero_lt_one hv' hw' hρ he hG
  exact Update.Clip.raise hg (div_nonneg (charge_nonneg m i a ρ zero_lt_one) (by positivity))
    h₁ (by unfold fee; omega) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
