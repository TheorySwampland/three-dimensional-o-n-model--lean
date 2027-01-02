module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Normalized
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source.Canon
import Mathlib.Tactic.Positivity

/-! Recover a full additional power in the canonical field by applying the physical interior estimate on the squared scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact

open Selection.Speed.Depth.Radial.Magnetic.Actual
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
open scoped Classical RealInnerProductSpace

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
open Actual.Stream (dual)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Spans Step Start Inputs)
open Residual (reach_pos)
open scoped Topology

variable {g : Filter ℕ} {Z : ℕ → Letters A} {L : ℕ} {a t : ℕ → ℕ}
    {G : ∀ s : Time, Reverse.Row A (S s.1)} {U : Time → Layers A}
    {b c d e : ℝ} {u v f M : ℕ}

open Actual.Overlap (Setting Stable)
open Actual.Update (average)
open Actual.Update.Dual (reading reading_apply)
open Actual.Update.Clip (order scale_cost)
open Actual.Update.Ring (input)
open Actual.Polynomial (charge)
open Chain.Scale.Report.Gain.Carrier.Tier (zero_decays)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)

open Actual.Physical (Centered)
open Actual.Stream (fieldError scaled)
open Chain.Scale.Report.Gain.Carrier (summed_scale)
open Actual.Update.Ring (Step)
open Chain.Scale.Report.Gain.Carrier.Tier (constant_shifts)

open Critical NonGaussian
open Selection.Letter.Packet.Field (Model)
open Actual.Inset (RouteTo)
open Chain.Scale.Report.Gain.Carrier (canon)

variable {Q : FieldLaw 2} {Δ : ℝ} {w : Model Q Δ m A}

omit [Nonempty A] in
theorem scaled_normal (hy : PositiveScale l y) (hu : Normal β hκ l y hq U)
    (n : ℕ) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ s in slice l (square y) B,
      Invariant β (scaled y n U s) ∧ Centered (summed (q s) (scaled y n U s)) := by
  filter_upwards [(hu _ (mul_pos two_pos hB)).filter_mono (outside hy hB)] with s hs
  refine ⟨Jet.symmetric_scale hs.1 _,?_⟩
  have hc := hs.2.1
  unfold Actual.Physical.Centered at hc ⊢
  rw [scaled,summed_scale,inner_smul_right,hc,mul_zero]

omit [Nonempty A] in
theorem recover_price (hy : PositiveScale l y) (hB : 0 < B)
    (hn : Normal β hκ l y hq U)
    (hk : 2 ≤ k)
    (hv : ∃ d > (0:ℝ), ∀ᶠ s in slice l (square y) B,
      Source.Bound (q s) k d (square y s.1) (summed (q s) (scaled y n U s))) :
    ∃ d > (0:ℝ), ∀ᶠ s in slice l y B, Decays (q s) k d (y s.1^(n+1)) (U s) := by
  obtain ⟨d,hd,hv⟩ := hv
  have hi := inside hy hB
  have hp := scale_slice hy B
  refine ⟨d/2,half_pos hd,?_⟩
  filter_upwards [hv.filter_mono hi,hn B hB,hp.pos,absorb_nat hp (by decide : 1 < 2)
    (Source.factor d)] with s hs hn h₀ ht
  have he := hs.canonical (positive (hq s) hκ) (by omega) hd
  change Decays _ _ _ _ (Jet.canonical (positive (hq s) hκ)
    (summed (q s) (scaled y n U s))) at he
  rw [scaled,summed_scale,map_smul,hn.2.2] at he
  have hc := he.scale (y s.1^n)
  rw [smul_inv_smul₀ (pow_pos h₀ n).ne',abs_of_pos (pow_pos h₀ n)] at hc
  refine hc.mono (by omega) le_rfl ?_
  rw [pow_add]
  exact mul_le_mul_of_nonneg_left ht (pow_pos h₀ n).le

variable [l.NeBot] [CompleteSpace X]
    (hν : IsFreeBoundaryState betaChi ν) (hε : ε ≤ cutoff hν)
    (W : Physical.System ν w g Z D ε L)
    (route : RouteTo ν w.interior κ ε (level hν) g Z l (square y) q S)
    (h : Setting ν δ w.interior w.U.letter l y q S)
    (hr : Stable ν δ) (hphysical : Update.Ring.Physical ν δ)
    (hl : Lower w.q κ) (ho : (0:Site) ∉ w.K.cell) (hm : 0 < m)
    (hs₀ : ∀ s, W.N ≤ S s)

include hν hε W route h hr hphysical hl ho hm hs₀

set_option maxHeartbeats 1200000 in
theorem increase (hn : Normal w.U.letter hκ l y hq U)
    (hv : Local l y q n U) (ht : Modulo l y hh j U) (hj : n+6 ≤ j)
    (hf : Forward w.K hκ l y hq hh n U) : Local l y q (n+1) U := by
  intro k hk B hB
  refine recover_price h.positive hB hn hk ?_
  exact bound hν hε W route (squared h) hr hphysical hl ho hm hs₀
    (scaled_price h.positive hv) (scaled_shift h.positive ht hj)
    (scaled_normal h.positive hn n) (scaled_forward h.positive hf) k hB

theorem iterate (hn : Normal w.U.letter hκ l y hq U)
    (hv : Local l y q 0 U) (ht : Modulo l y hh j U)
    (hf : ∀ i < n, Local l y q i U → Forward w.K hκ l y hq hh i U) (hj : n+6 ≤ j) :
    Local l y q n U := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    have hu := ih (fun i hi => hf i (by omega)) (by omega)
    exact increase hν hε W route h hr hphysical hl ho hm hs₀ hn hu ht (by omega) (hf n (by omega) hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact
end
