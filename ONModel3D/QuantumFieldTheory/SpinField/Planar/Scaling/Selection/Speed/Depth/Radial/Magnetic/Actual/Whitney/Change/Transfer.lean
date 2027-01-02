module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Change.Local
import Mathlib.Tactic.Positivity

/-! Select all moment thresholds before the rates. The same representative works for all inner panels, all bounded tests and all admissible central insertions. -/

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

open Update (central)
open Actual.Whitney.Common (Observation Holds)

def Transfer (hc : Meet.Mixing.Interior K) (hκ : 0 < κ)
    (hp : ∀ i, Lower (p i) κ) (hq : ∀ i, Lower (q i) κ)
    (hh : ∀ i, Homogeneous (q i)) (l : Filter ℕ) (y : ℕ → ℝ)
    (B : ℝ) (V : Time → Layers A) (d k n J₀ : ℕ) : Prop :=
  ∃ L : ℕ, ∃ hL : 1 ≤ L,
    ∀ {J : ℕ}, J₀ ≤ J → ∀ {e b : ℝ} {u : ℕ} {A₀ : Time → Layers A},
      0 < e → 0 < b → base l y B hh V A₀ J e b u →
    ∀ {I : Type} {t : Filter I} {σ : I → Time} {s : I → ℕ},
      Tendsto σ t (slice l y B) → Panel t (fun i => y (σ i).1) s →
    ∀ᶠ i in t, ∀ {r}, Update.Clip.reach d*r ≤ s i → ∀ {P : Layers A},
      Decays (p (σ i)) (2*J) e (y (σ i).1^5) P →
      Available hc hκ hp hq d k n r (room hL m (s i)) e (y (σ i).1) (σ i) (A₀ (σ i)) P ∧
      ∀ {W : Layers A}, Decays (p (σ i)) (2*J) e (y (σ i).1^5) W →
        Observation (s := s i) (m := m) (positive (hp (σ i)) hκ) (positive (hq (σ i)) hκ)
          r (order d k) e (y (σ i).1^(n+1))
          (central m (s i) W) (central m (s i) (sharpen (p (σ i)) (q (σ i)) W))

include h in
set_option maxHeartbeats 1200000 in
theorem transfer (hν : IsFreeBoundaryState betaChi ν) (hδ : δ ≤ (display hν).choose)
    (v : Setting ν δ hc β l y p S) (hr : Overlap.Uniform ν δ)
    (hB : 0 < B) (hd : 2*(n+1) ≤ d) (hk : 2 ≤ k) :
    ∃ J₀ ≥ 2, Transfer hc hκ hp hq hh l y B V d k n J₀ := by
  obtain ⟨M,hM,C,hC,hT⟩ := Finite.tilt d k (by omega) (by omega)
  obtain ⟨J₁,L,hL,h₀⟩ := source h hr hB (by omega : 2 ≤ d) hM
  refine ⟨max 2 (max J₁ (need M d n k)),le_max_left ..,L,hL,?_⟩
  intro J hJ e b u A₀ he hb ha I t σ s ht hS
  have hj := (le_max_right ..).trans hJ
  have hj₁ := (le_max_left ..).trans hj
  have hj₂ := (le_max_right ..).trans hj
  have hy := slow_time h.positive ht
  have h₁ := local_pair h hν hδ v hB ht hS hL hd hk hM hC hT hj₂ he
  have h₂ := Bounds.pair hy hS (p := p ∘ σ) (q := q ∘ σ)
    (fun i => positive (hp (σ i)) hκ) (fun i => positive (hq (σ i)) hκ)
    (nearby h hB ht) m (n+1) (order d k) (order_ge _ _ hk) he
  have hj₃ := (need_ge M d n k).trans hj₂
  have hj₄ : Bounds.need (n+1) (order d k) ≤ J := (Nat.le_add_left ..).trans hj₂
  filter_upwards [h₀ hj₁ he hb ha ht hS,h₁,h₂,ht.eventually ha,ht.eventually
    (v.step (le_refl δ) B hB),hy.pos,hy.zero.eventually_le_const
    (by norm_num : (0:ℝ) < 1/4)] with i hs hl hpq hA hv hi hu r hr' P hP
  refine ⟨hl hr' hA.1 hP hs,?_⟩
  intro W hW
  exact Common.marked (by have := order_ge d k hk; omega) hi (by linarith only [hu])
    (hW.mono (hj₃.trans (Nat.le_mul_of_pos_left _ two_pos)) le_rfl le_rfl)
    (hpq hv.1.homogeneous (hh (σ i)) W
      (hW.mono (hj₄.trans (Nat.le_mul_of_pos_left _ two_pos)) le_rfl le_rfl)).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Change
end
