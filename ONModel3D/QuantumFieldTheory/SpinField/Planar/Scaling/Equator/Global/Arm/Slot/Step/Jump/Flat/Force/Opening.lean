module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Opening.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Opening.Room
import Mathlib.Tactic.Linarith

/-! # Opening a right-angle seam at the end of a straight strip

The remote set is arbitrary beyond the two distant sides of the
conditioning window. Its diameter does not enter the estimate.
The two straight tests are at one sixteenth of the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Opening

open MeasureTheory Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)

open Slot (charge)

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {κ c d : ℝ}

theorem bound (h : Box S Λ R) (ht : TranslationInvariant S) (hc : 0 ≤ c) (_hd : 0 < d)
    (hS : ∀ᵐ ω ∂Sweep.law, Window.Pulse.Tube.Box.Bound Λ R ω c d)
    (hk : 0 < κ) (hu : κ ≤ 1/1024) :
    ∃ C : ℝ, ∀ᶠ r in atTop, ∀ V : Set ℂ, Sweep.Window V →
      V ⊆ {z : ℂ | r < z.re ∨ z.im < -2*r} →
      charge S (square r) (base r) V ≤ C +
        2 * one S (6*(r/16)/5) (4*(r/16)) (r/16) (2*(κ*r)) := by
  refine ⟨3 * budget c κ,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_id.const_mul_atTop hk).eventually_ge_atTop (4*d)] with r hr hf V hv ha
  have hw : d ≤ κ*r/4 := by linarith only [show 4*d ≤ κ*r from hf]
  have hs := average_bound (S := S) (window_base r) (window_square r) hv
    (window_record r (κ*r)) (hS.mono fun _ hg => sample_bound h hc hk hu hr hw hg hv ha)
  have hc' := Room.price_le h.submod h.exterior ht hr (mul_pos hk hr)
    (show κ*r ≤ r/1024 by linarith only [mul_le_mul_of_nonneg_right hu hr.le]) hv ha
  linarith only [hs,hc']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Opening
end
