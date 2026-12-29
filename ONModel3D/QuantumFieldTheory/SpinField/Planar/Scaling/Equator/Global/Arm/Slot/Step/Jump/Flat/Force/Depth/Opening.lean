module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Depth.Opening.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Depth.Opening.Room
import Mathlib.Tactic.Linarith

/-! Increasing the length changes the panel budget. The two
straight endpoint tests still have radius `r/16`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Depth.Opening

open MeasureTheory Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)

open Slot (charge)
open Force.Opening (average_bound budget)

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {M κ c d : ℝ}

theorem bound (h : Box S Λ R) (ht : TranslationInvariant S) (hc : 0 ≤ c) (_hd : 0 < d)
    (hS : ∀ᵐ ω ∂Sweep.law, Window.Pulse.Tube.Box.Bound Λ R ω c d)
    (hk : 0 < κ) (hu : κ ≤ 1/1024) (hM : 1 ≤ M) :
    ∃ C : ℝ, ∀ᶠ r in atTop, ∀ V : Set ℂ, Sweep.Window V →
      V ⊆ {z : ℂ | r < z.re ∨ z.im < -(M+1)*r} →
      charge S (square M r) (base M r) V ≤ C +
        2 * one S (6*(r/16)/5) (4*(r/16)) (r/16) (2*(κ*r)) := by
  refine ⟨3 * budget c (κ/(M+1)),?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_id.const_mul_atTop hk).eventually_ge_atTop (4*d)] with r hr hf V hv ha
  have hw : d ≤ κ*r/4 := by linarith only [show 4*d ≤ κ*r from hf]
  have hs := average_bound (S := S) (window_base M r) (window_square M r) hv
    (window_record M r (κ*r)) (hS.mono fun _ hg => sample_bound hM h hc hk hu hr hw hg hv ha)
  have hc' := Room.price_le h.submod h.exterior ht hM hr (mul_pos hk hr)
    (show κ*r ≤ r/1024 by linarith only [mul_le_mul_of_nonneg_right hu hr.le]) hv ha
  linarith only [hs,hc']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Depth.Opening
end
