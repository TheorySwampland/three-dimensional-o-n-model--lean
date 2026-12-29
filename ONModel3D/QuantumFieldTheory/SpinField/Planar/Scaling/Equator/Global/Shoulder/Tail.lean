module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Tail
import Mathlib.MeasureTheory.Measure.Continuity

/-! The last unread intervals have empty intersection. Their total cost
vanishes by continuity from above and the actual one-site bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move

namespace Read

open Tent Crown
variable {S : Finset Sweep.Site → ℝ} {x L d K M b α : ℝ} {j : ℕ}
    {f p : ℝ → ℝ}

theorem vanish (hs : StripEntropy S b) (hd : 0 < d)
    (f : ℝ → ℝ) (L K M x : ℝ) :
    Tendsto (rest S f L d K M x) atTop (𝓝 0) := by
  let T := tail f L d K M x
  have hw (n : ℕ) : Sweep.Window (T n) := window_tail ..
  have hm : Antitone T := by
    intro i j hij z hz
    exact ⟨hz.1,((node_strict hd).monotone hij).trans hz.2⟩
  have hi : (⋂ j, T j) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hz' := mem_iInter.mp hz
    have h : |z.re-x| < d := (hz' 0).1.1.1
    obtain ⟨j,hj⟩ := (locate (abs_nonneg _) h)
    exact hj.2.not_ge (hz' (j+1)).2
  have hlim := tendsto_measure_iInter_atTop (μ := volume)
    (fun n => (hw n).measurable.nullMeasurableSet) hm
    ⟨0,(hw 0).bounded.measure_lt_top.ne⟩
  rw [hi,measure_empty] at hlim
  have hz : Tendsto (fun n => volume.real (T n)) atTop (𝓝 0) := by
    simpa only [measureReal_def,Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim

  have hh : Tendsto (fun n => volume.real (T n)*b + volume.real (T n)*b) atTop (𝓝 0) := by
    simpa only [zero_mul,add_zero] using (hz.mul_const b).add (hz.mul_const b)
  refine squeeze_zero_norm' ?_ hh
  filter_upwards with n
  rw [Real.norm_eq_abs,rest,fee_eq,Buffer.price]
  exact (abs_add_le ..).trans
    (add_le_add (Arm.Slot.Step.increment hs.site (hw n)
      ((inside (window_frame ..) (measurable_cut ..)).sdiff (hw n)))
      (Arm.Slot.Step.increment hs.site (hw n)
      ((outside (window_frame ..) (measurable_cut ..)).sdiff (hw n))))

end Read

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
