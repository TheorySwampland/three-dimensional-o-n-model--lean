module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Stem
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Erase.Limit
import Mathlib.Tactic.Linarith

/-! The finite cutoff is common to the seam and the step. Its limit
controls the single vertical reading at twice the probe width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided
open Slot (charge)

open Window.Pulse.Tube (Box)

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {κ c d b K : ℝ}

theorem bound (h : Box S Λ R) (ht : TranslationInvariant S) (hc : 0 ≤ c) (hd : 0 < d)
    (hS : ∀ᵐ ω ∂Sweep.law, Window.Pulse.Tube.Box.Bound Λ R ω c d)
    (hk : 0 < κ) (hu : κ ≤ 1/1024) (hs : StripEntropy S b)
    (hext : ExteriorDecay S) (hφ : Inner.FlipInvariant S) (hK : 0 ≤ K)
    (hh : Step.HalfBound S K) :
    ∃ C : ℝ, ∀ᶠ r in atTop, ∀ T H : ℝ, 2*r < T → 0 < H →
      r * F S T H (2*r) ≤ C + 2 * one S (6*(r/16)/5) (4*(r/16)) (r/16) (2*(κ*r)) +
        2*r * Erase.tail S (r/2) := by
  obtain ⟨C,hC⟩ := Opening.bound h ht hc hd hS hk hu
  refine ⟨C,?_⟩
  filter_upwards [hC,eventually_gt_atTop (0:ℝ)] with r ha hr T H hT hH
  have he := Erase.deep hs hext hφ hK hh
    (show r/2 < T-r/2 by linarith) (half_pos hr)
    (show r/2 ≤ H+r/2 by linarith) hr
  apply le_of_forall_pos_le_add
  intro ε hε
  refine (lower hs hr T H).trans (le_of_tendsto (charge_limit hs T H hr) ?_)
  filter_upwards [he ε hε,eventually_gt_atTop r] with L hb hL
  rw [split_X hr hT,Slot.chain_left S (window_tip r) (window_stem T r)
    (window_cutD T L) (window_cutZ H r L hr),add_assoc]
  exact add_le_add (tip_le hs.submod ht hr hT hL ha)
    ((stem_le hs.submod ht hr hT hL).trans hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force
end
