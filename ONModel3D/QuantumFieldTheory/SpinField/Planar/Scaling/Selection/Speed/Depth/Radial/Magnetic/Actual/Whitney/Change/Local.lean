module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Change.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Build both local comparisons at a radius chosen after the expansion degree, keeping the original physical detector and time coordinate. -/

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
open NonGaussian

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

open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open Update.Ring (Step)
open Bounds (Covers)

include h in
set_option maxHeartbeats 1200000 in
theorem local_pair (hν : IsFreeBoundaryState betaChi ν) (hδ : δ ≤ (display hν).choose)
    (v : Setting ν δ hc β l y p S)
    (hB : 0 < B) (ht : Tendsto σ t (slice l y B))
    (hS : Panel t (fun i => y (σ i).1) s) (hL : 1 ≤ L)
    (hd : 2*(n+1) ≤ d) (hk : 2 ≤ k)
    (hM : 1 ≤ M) {C : ℝ} (hC : 0 < C) (hT : Finite.Tilt d k M C)
    (hJ : need M d n k ≤ J) (he : 0 < e) :
    ∀ᶠ i in t,
      ∀ {r₀}, Update.Clip.reach d*r₀ ≤ s i →
      ∀ {H P : Layers A}, Decays (q (σ i)) (2*J) e (y (σ i).1^3) H →
        Decays (p (σ i)) (2*J) e (y (σ i).1^5) P →
      Common.Source hc (positive (hp (σ i)) hκ) (positive (hq (σ i)) hκ)
        (positive (hq (after (σ i))) hκ) (room hL m (s i)) H d M (Real.sqrt (y (σ i).1)) →
      Available hc hκ hp hq d k n r₀ (room hL m (s i)) e (y (σ i).1) (σ i) H P := by
  have hy := slow_time h.positive ht
  have h₀ := order_ge d k hk
  have h₁ := Common.localize (A := A) hν hδ hy hS m L d (n+1) k hL hk he
  have h₂ := Common.energy_weak (A := A) hy
    (((hS.combined hy m).multiple hy hL).combined hy m) hM he
  have h₃ := Bounds.pair hy hS (p := p ∘ σ) (q := q ∘ σ)
    (fun i => positive (hp (σ i)) hκ) (fun i => positive (hq (σ i)) hκ)
    (nearby h hB ht) m (n+1) (order d k) h₀ he
  have h₄ := (need_ge M d n k).trans hJ
  have h₅ : Bounds.need (n+1) (order d k) ≤ J := (Nat.le_add_left ..).trans hJ
  have h₆ : M ≤ J := (Nat.le_add_right ..).trans hJ
  filter_upwards [h₁,h₂,h₃,ht.eventually (v.step (le_refl δ) B hB),
    ht.eventually (h.step (le_refl δ) B hB),hy.pos,hy.zero.eventually_le_const
    (by norm_num : (0:ℝ) < 1/4),absorb_nat hy (Nat.lt_succ_self n) (Common.cost d),
    absorb_nat hy (Nat.lt_succ_self n) (2*(C+Common.cost d))]
    with i ha hb hc' hv hq' hi hu hd₁ hd₂ r₀ hr H P hH hP hs
  have hh₁ := hv.1.homogeneous
  have hh₂ := hq'.1.homogeneous
  have hV := hc' hh₁ hh₂ P
    (hP.mono (h₅.trans (Nat.le_mul_of_pos_left _ two_pos)) le_rfl le_rfl)
  have hj := h₄.trans (Nat.le_mul_of_pos_left J two_pos)
  intro F G hg
  exact Common.compare hk hi (by linarith only [hu]) hC hd hd₁ hd₂ hs hT hq'.1.push
    (hb _ hh₂ (hH.mono (Nat.mul_le_mul_left 2 h₆) le_rfl le_rfl))
    (hH.mono hj le_rfl le_rfl) (hP.mono hj le_rfl le_rfl)
    (ha hc _ _ hv.1 hr) (ha hc _ _ hq'.1 hr) hV.2 hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Change
end
