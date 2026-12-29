module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Improvement
import Mathlib.Tactic.Linarith

/-! # The polygon estimate improves the discarded part of the arm

For each angular cut the mesh is fixed independently of the time and
of the arm estimate in use. Only the edge term requires a time shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M : ℝ}

theorem gain (hs : StripEntropy S M) (hf : FlipInvariant S)
    (he : Transfer S) (hc : SeamBudget S) (z : ℝ) (k : ℕ) :
    Gain S (Potential.opening z) k := by
  obtain ⟨C,N,hC,hC'⟩ := he k
  obtain ⟨F,J,hF,hF'⟩ := hc k
  obtain ⟨D,hD,hD'⟩ := choice z (max N J) hC hF
  refine ⟨D,hD,?_⟩
  filter_upwards [hD'] with j hj H A d hi hA hd hu t
  let b := Potential.opening z
  let w := length (b (2*j))
  have hb : 0 < b j := exp_pos _
  obtain ⟨n,hn,hn',hw,hnw,hv,hcut,hprice⟩ := hj
  have hδ := mul_nonneg hd (hi.nonneg t)
  have hl : 0 ≤ log ((n:ℝ)*w) := log_nonneg ((by norm_num : (1:ℝ) ≤ 1000).trans hnw)
  have hedge := hC' n ((le_max_left ..).trans hn) w hw hnw t A (d * H t * (1+log ((n:ℝ)*w)))
    hA (mul_nonneg hδ (add_nonneg zero_le_one hl)) (hu.translated hi hd _ _)
  have hseam := hF' n ((le_max_right ..).trans hn) w hw hnw t
  have hm := hu.loss hs t (half_pos hb).le hw
  refine (arc_split hs hf hn' hw hnw hv hb hcut k t).trans ?_
  refine le_trans ?_ (hprice A (d*H t) hA hδ)
  exact add_le_add (mul_le_mul_of_nonneg_left hm (div_nonneg hw.1.le (hw.1.trans_le hv).le))
    (mul_le_mul_of_nonneg_left (add_le_add hedge (mul_le_mul_of_nonneg_left hseam hb.le))
      (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage
end
