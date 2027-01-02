module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Column.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Change.Apply
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Select one high moment sufficient to control the infinite tails after both changes of input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Column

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

open Chain.Scale.Report.Gain.Carrier.Balance (NormLE)
open Chain.Scale.Report.Gain.Carrier.Tier (sharpen_decays)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold
open Update.Ring (Step)
open Residual (next_slice)

include h in
theorem after_near (hB : 0 < B) : Bounds.Near (slice l y B) (fun s => y s.1)
    (p ∘ after) (q ∘ after) := by
  intro k hk
  obtain ⟨a,ha⟩ := h.near k hk (B+1) (by positivity)
  exact ⟨a,(next_slice h.positive B).eventually ha⟩

include h in
set_option maxHeartbeats 950000 in
theorem reserve (v : Setting ν δ hc β l y p S) (hr : Overlap.Uniform ν δ)
    (hB : 0 < B) (hk : 2 ≤ k) (he : 0 < e) (hj : order d (2*k) ≤ J) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ),
      ∀ᶠ i in slice l y B, ∀ H P U : Layers A,
        Decays (q i) (2*J) e (y i.1^3) H →
        Decays (p i) (2*J) e (y i.1^5) P → Decays (p i) (2*J) e (y i.1^5) U →
        Decays (p (after i)) (2*k) c C (finite hc (positive (hp i) hκ) (d+1) P U) ∧
        Decays (q (after i)) (2*k) c C (finite hc (positive (hq i) hκ) (d+1)
          (H+sharpen (p i) (q i) P) (sharpen (p i) (q i) U)) := by
  obtain ⟨c,hc',C,hC,ht⟩ := decay hr.screen m d (2*k) (by omega) he
  have hy := scale_slice h.positive B
  have ho := Change.order_ge d (2*k) (by omega)
  have hu := hj.trans (Nat.le_mul_of_pos_left J two_pos)
  refine ⟨c,hc',C,hC,?_⟩
  filter_upwards [v.step (le_refl δ) B hB,h.step (le_refl δ) B hB,hy.pos,
    hy.zero.eventually_le_const (by norm_num : (0:ℝ) < 1/4)] with i hv he' hi hi' H P U hH hP hU
  have h₀ : 4*y i.1 ≤ 1 := by linarith only [hi']
  obtain ⟨hP₁,hP₂⟩ := Common.tiny_field hi h₀ (positive (hp i) hκ)
    (positive (hq i) hκ) (hP.mono hu le_rfl le_rfl) (by omega)
  obtain ⟨hU₁,hU₂⟩ := Common.tiny_field hi h₀ (positive (hp i) hκ)
    (positive (hq i) hκ) (hU.mono hu le_rfl le_rfl) (by omega)
  have h₁ : y i.1^3 ≤ y i.1 := pow_le_of_le_one hi.le (by linarith only [hi']) (by decide)
  have h₂ : y i.1^3 ≤ 1 := h₁.trans (by linarith only [hi'])
  refine ⟨ht hc _ (positive (hp (after i)) hκ) hv.1 (hP₁.mono le_rfl le_rfl h₂)
    (hU₁.mono le_rfl le_rfl h₂),ht hc _ (positive (hq (after i)) hκ) he'.1 ?_
    (hU₂.mono le_rfl le_rfl h₂)⟩
  exact (Residual.sum_layers (by omega) (hH.mono hu le_rfl le_rfl) hP₂).mono
    le_rfl le_rfl (by linarith only [h₁,h₀,hi])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Column
end
