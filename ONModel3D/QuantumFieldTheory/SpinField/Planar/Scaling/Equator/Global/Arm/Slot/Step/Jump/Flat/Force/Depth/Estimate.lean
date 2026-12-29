module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Depth.Rest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Erase.Limit
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Depth

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided
open Slot (charge)

variable {S : Finset Sweep.Site → ℝ} {M b K T H r A : ℝ}

theorem estimate (hs : StripEntropy S b)
    (hext : ExteriorDecay S) (hφ : Inner.FlipInvariant S) (hK : 0 ≤ K)
    (hh : Step.HalfBound S K) (hr : 0 < r) (hM : 1 ≤ M)
    (hT : (2*M+1)*r < T) (hH : 0 < H)
    (ha : ∀ V : Set ℂ, Sweep.Window V → V ⊆ {z : ℂ | r < z.re ∨ z.im < -(2*M+1)*r} →
      charge S (square (2*M) r) (base (2*M) r) V ≤ A) :
    r * F S T H (2*r) ≤ A + 2*r * Erase.tail S (M*r) := by
  have hm := mul_pos (zero_lt_one.trans_le hM) hr
  have hn : 2*M*r < T := by linarith only [hT,hr]
  have hp : 0 < 2*M*r := by linarith only [hm]
  have he := Erase.deep hs hext hφ hK hh
    (show 2*M*r/2 < T-2*M*r/2 by linarith) (half_pos hp)
    (show 2*M*r/2 ≤ H+2*M*r/2 by linarith) hr
  rw [show M*r = 2*M*r/2 by ring]
  apply le_of_forall_pos_le_add
  intro ε hε
  refine (lower hs hr T H).trans (le_of_tendsto (charge_limit hs T H hr) ?_)
  filter_upwards [he ε hε,eventually_gt_atTop r] with L hb hL
  rw [split hp hn r,Slot.chain_left S (window_endBlock r (2*M*r)) (window_rest T r hp)
    (window_cutD T L) (window_cutZ H r L hr),add_assoc]
  exact add_le_add (end_le hs.submod hs.translate hr hT hL ha)
    ((rest_le hs.submod hs.translate hr hp hn hL).trans hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Depth
end
