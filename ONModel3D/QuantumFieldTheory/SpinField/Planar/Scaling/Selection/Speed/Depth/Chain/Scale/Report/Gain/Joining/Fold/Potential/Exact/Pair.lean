module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Evolution
import Mathlib.Tactic.Positivity

/-! Centering, canonicity and the shift class of the exact difference on the moving interval. -/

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
open Chain.Scale.Report.Gain.Carrier.Tier (constant_shifts)

open Chain.Scale.Report.Gain.Carrier.Tier (decays_sub)
open Actual.Update.Power (secantCost_nonneg)
variable {W : Time → Layers A} {N₀ : ℕ}

omit [Nonempty A] in
theorem Local.lower (h : Local l y q n U) (hy : PositiveScale l y) (hj : j ≤ n) :
    Local l y q j U := by
  intro k hk B hB
  obtain ⟨d,hd,ht⟩ := h k hk B hB
  have hz := scale_slice hy B
  refine ⟨d,hd,?_⟩
  filter_upwards [ht,hz.pos,hz.zero.eventually_le_const one_pos] with s ht hp hs
  exact ht.mono le_rfl le_rfl (pow_le_pow_of_le_one hp.le hs hj)

omit [Nonempty A] in
theorem Local.difference (hU : Local l y q 6 U) (hV : Local l y q 6 V) (hy : PositiveScale l y) :
    Local l y q 0 (U-V) := by
  intro k hk B hB
  obtain ⟨a,ha,hu⟩ := hU k hk B hB
  obtain ⟨b,hb,hv⟩ := hV k hk B hB
  refine ⟨min a b,lt_min ha hb,?_⟩
  filter_upwards [hu,hv,absorb_nat (scale_slice hy B) (by decide : 0 < 6) 2] with s hu hv hs
  rw [two_mul] at hs
  exact (decays_sub (by omega : 1 ≤ k) (hu.mono le_rfl (min_le_left ..) le_rfl)
    (hv.mono le_rfl (min_le_right ..) le_rfl)).mono le_rfl le_rfl hs

omit [Nonempty A] in
theorem Local.summed (hU : Local l y q 6 U) (hV : Local l y q 6 V) (hB : 0 < B) :
    ∀ᶠ s in slice l y B,
      summed (q s) ((U-V) s) = summed (q s) (U s) - summed (q s) (V s) := by
  obtain ⟨a,ha,hu⟩ := hU 2 le_rfl B hB
  obtain ⟨b,hb,hv⟩ := hV 2 le_rfl B hB
  filter_upwards [hu,hv] with s hu hv
  exact Overlap.summed_difference (lt_min ha hb) (hu.mono le_rfl (min_le_left ..) le_rfl)
    (hv.mono le_rfl (min_le_right ..) le_rfl)

omit [Nonempty A] in
theorem Paired.modulo (h : Paired l y hh j U V)
    (hU : Local l y q 6 U) (hV : Local l y q 6 V) :
    Modulo l y hh j (U-V) := by
  intro k hk B hB
  obtain ⟨d,hd,b,hb,u,ht⟩ := h k hk B hB
  refine ⟨d,hd,b,hb,u,?_⟩
  filter_upwards [ht,Local.summed hU hV hB] with s ht he
  rwa [he]

omit [Nonempty A] in
theorem Normal.sub (hU : Normal β hκ l y hq U) (hV : Normal β hκ l y hq V)
    (hu : Local l y q 6 U) (hv : Local l y q 6 V) :
    Normal β hκ l y hq (U-V) := by
  intro B hB
  filter_upwards [hU B hB,hV B hB,Local.summed hu hv hB] with s h₁ h₂ he
  obtain ⟨h₃,h₄,h₅⟩ := h₁
  obtain ⟨h₆,h₇,h₈⟩ := h₂
  rw [he]
  refine ⟨?_,?_,?_⟩
  · intro i a x
    simp only [Pi.sub_apply,h₃ i a x,h₆ i a x]
  · unfold Actual.Physical.Centered at h₄ h₇ ⊢
    rw [inner_sub_right,h₄,h₇,sub_zero]
  rw [map_sub,h₅,h₈]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact
end
