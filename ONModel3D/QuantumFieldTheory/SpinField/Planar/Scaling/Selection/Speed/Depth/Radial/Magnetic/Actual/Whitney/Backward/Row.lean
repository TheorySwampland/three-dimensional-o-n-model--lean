module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Total
import Mathlib.Tactic.Positivity

/-! Retain one dual exponent for the signed rows before choosing the auxiliary representative. -/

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

def row (hκ : 0 < κ) (hp : ∀ i, Lower (p i) κ) (S : ℕ → ℕ)
    (F : ∀ i : Time, Reverse.Row A (S i.1)) (i : Time) :=
  total (positive (hp i) hκ) (F i)

def error (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hp : ∀ i, Lower (p i) κ)
    (S : ℕ → ℕ) (j : ℕ) (P : Time → Layers A)
    (F : ∀ i : Time, Reverse.Row A (S i.1)) (i : Time) :=
  gap hc (positive (hp i) hκ) (length j) (P i)
    (row hκ hp S F i) (row hκ hp S F (after i))

def Rows (l : Filter ℕ) (y : ℕ → ℝ) (p : Time → Letters A) (S : ℕ → ℕ)
    (F : ∀ i : Time, Reverse.Row A (S i.1)) (k : ℕ) : Prop :=
  ∀ B > (0:ℝ), ∃ a : ℕ, ∀ᶠ i in slice l y B,
    Cost (p i) k a 1 (F i) ∧ Cost (p (after i)) k a 1 (F (after i))

omit [Nonempty A] in
theorem rows (hy : PositiveScale l y)
    (hF : ∀ B > (0:ℝ), ∃ a : ℕ, ∀ᶠ i in slice l y B, Cost (p i) w a (y i.1^n) (F i))
    (hk : w ≤ k) : Rows l y p S F k := by
  intro B hB
  obtain ⟨a,ha⟩ := hF (B+1) (by positivity)
  have hs := subinterval hy (show B ≤ B+1 from le_add_of_nonneg_right zero_le_one)
  have hz := scale_slice hy B
  refine ⟨a,?_⟩
  filter_upwards [ha.filter_mono hs,(next_slice hy B).eventually ha,hz.pos,
    hz.zero.eventually_le_const one_pos] with i h₁ h₂ hi hu
  have hv := pow_le_one₀ hi.le hu (n := n)
  exact ⟨h₁.mono (pow_nonneg hi.le _) hk le_rfl hv,h₂.mono (pow_nonneg hi.le _) hk le_rfl hv⟩

include h g in
theorem row_bound : ∃ k ≥ 2, Rows l y p S Gp k ∧ Rows l y q S (moved hκ hq p S Gp) k := by
  obtain ⟨k,hk,hu⟩ := g.small
  obtain ⟨k',_,hv⟩ := Dual.small h g
  exact ⟨max k k',hk.trans (le_max_left ..),
    rows h.positive (n := 7) (fun _ hB => Stream.small_row h.positive hu hB) (le_max_left ..),
    rows h.positive hv (le_max_right ..)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward
end
