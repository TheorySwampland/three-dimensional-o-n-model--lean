module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Infinity

/-! The independent limits in width and depth imply the corresponding
limit along expanding squares. No uniform convergence rate is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Jump

variable {S : Finset Sweep.Site → ℝ} {b K : ℝ}

theorem exterior (hs : StripEntropy S b) (he : ExteriorMonotone S)
    (hext : ExteriorDecay S) (hf : Inner.FlipInvariant S) (hK : 0 ≤ K)
    (hh : Step.HalfBound S K) :
    Vanish (fun r => Flat.one S r r) := by
  intro r e hr hp
  have ha : 0 < r/8 := by positivity
  have ht := (Flat.Pairing.diagonal_tendsto hs he (r/8) e).add
    (Flat.Pairing.cover_tendsto hs he (r/8) e)
  rw [Flat.Infinity.vanish hs he hext hf hK hh ha hp] at ht
  refine tendsto_order.2 ⟨fun x hx => ?_,fun x hx => ?_⟩
  · refine .of_forall fun W => hx.trans_le ?_
    apply Arm.Buffer.nonneg he (Flat.window_bar ..) (Flat.window_bottom ..)
      ((Flat.window_top ..).sdiff (Flat.window_bar ..))
      (disjoint_left.mpr fun _ hz hw => hw.2 hz)
    refine disjoint_left.mpr fun z hz hu => (show z.im < 0 from hz.2).not_ge ?_
    exact hu.elim (fun h => h.2.1) (fun h => h.1.2)
  obtain ⟨W,hw⟩ := (ht.eventually (gt_mem_nhds hx)).exists
  have hv := (Flat.Pairing.base_tendsto hs he (r/8) e W W).add
    (Flat.Pairing.roof_tendsto hs he (r/8) e W W)
  obtain ⟨H,hH⟩ := (hv.eventually (gt_mem_nhds hw)).exists
  change Flat.Pairing.south S (r/8) e W W H + Flat.Pairing.north S (r/8) e W W H < x at hH
  rw [← Flat.Pairing.one_eq] at hH
  filter_upwards [eventually_ge_atTop W,eventually_ge_atTop H] with L h₁ h₂
  exact (Flat.one_mono hs.submod h₁ h₂ (r/8) e).trans_lt hH

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate
end
