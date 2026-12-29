module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Depth.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Depth.Opening
import Mathlib.Tactic.Linarith

/-! # Right-angle force at a prescribed multiple of the radius

The near rectangle has height twice the tail threshold. Its two
straight probes retain their original widths and thicknesses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Depth

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

open Window.Pulse.Tube (Box)

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {κ c d b K M : ℝ}

theorem bound (h : Box S Λ R) (ht : TranslationInvariant S) (hc : 0 ≤ c) (hd : 0 < d)
    (hS : ∀ᵐ ω ∂Sweep.law, Window.Pulse.Tube.Box.Bound Λ R ω c d)
    (hk : 0 < κ) (hu : κ ≤ 1/1024) (hs : StripEntropy S b)
    (hext : ExteriorDecay S) (hφ : Inner.FlipInvariant S) (hK : 0 ≤ K)
    (hh : Step.HalfBound S K) (hM : 1 ≤ M) :
    ∃ C : ℝ, ∀ᶠ r in atTop, ∀ T H : ℝ, (2*M+1)*r < T → 0 < H →
      r * F S T H (2*r) ≤ C + 2 * one S (6*(r/16)/5) (4*(r/16)) (r/16) (2*(κ*r)) +
        2*r * Erase.tail S (M*r) := by
  obtain ⟨C,hC⟩ := Opening.bound h ht hc hd hS hk hu (show 1 ≤ 2*M by linarith)
  refine ⟨C,?_⟩
  filter_upwards [hC,eventually_gt_atTop (0:ℝ)] with r ha hr T H hT hH
  exact estimate hs hext hφ hK hh hr hM hT hH ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Depth
end
