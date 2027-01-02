module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward.Row
import Mathlib.Tactic.Positivity

/-! Use the measured endpoint displacement on both the present and the following row. The accuracy is available before the cutoff is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward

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
open Meet.Taylor (table)

variable {I : Type} {t : Filter I} {σ : I → Time} {s R : I → ℕ}
    {e b : ℝ} {d L J M u : ℕ} {A₀ U : Time → Layers A}

variable (h : Stream.Data ν δ hc β r μ hκ l y hp hq hh V D hN hs)

open Residual (subinterval next_slice)
open Update.Clip (length gap)
open Actual.Update.Dual (reading Priced)
open Update.Ring (Physical Step)
open Actual.Stream (Choice pair terms)
open Actual.Overlap (excess)
open Actual.Whitney.Dual (moved)

variable (g : Trial hc β hκ l y hp hhp S P Gp Tp j)
    {a c w M₀ J₀ i : ℕ}

include h g in
theorem accuracy (n : ℕ) (hB : 0 < B) :
    ∃ a : ℕ, ∀ᶠ i in slice l y B,
      Near (row hκ hq S (moved hκ hq p S Gp) i) (row hκ hp S Gp i) a (y i.1^n) ∧
      Near (row hκ hq S (moved hκ hq p S Gp) (after i))
        (row hκ hp S Gp (after i)) a (y i.1^n) := by
  obtain ⟨a,ha⟩ := Dual.read h g n (B+1) (by positivity)
  have hs := subinterval h.positive (show B ≤ B+1 from le_add_of_nonneg_right zero_le_one)
  refine ⟨a,?_⟩
  filter_upwards [ha.filter_mono hs,(next_slice h.positive B).eventually ha] with i h₁ h₂
  exact ⟨near h₁,near h₂⟩

omit [Nonempty A] in
theorem Rows.price (hF : Rows l y p S F k) (hB : 0 < B) (hk : 2 ≤ k)
    (hκ : 0 < κ) (hp : ∀ i, Lower (p i) κ) :
    ∃ a : ℕ, ∀ᶠ i in slice l y B, Update.Dual.Priced (p i) k a 2 (row hκ hp S F i) ∧
      Update.Dual.Priced (p (after i)) k a 2 (row hκ hp S F (after i)) ∧
      row hκ hp S F i 1 = row hκ hp S F (after i) 1 := by
  obtain ⟨a,ha⟩ := hF B hB
  refine ⟨a,?_⟩
  filter_upwards [ha] with i hi
  exact ⟨cost _ (by omega) hi.1,cost _ (by omega) hi.2,
    (one _ hi.1).trans (one _ hi.2).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward
end
