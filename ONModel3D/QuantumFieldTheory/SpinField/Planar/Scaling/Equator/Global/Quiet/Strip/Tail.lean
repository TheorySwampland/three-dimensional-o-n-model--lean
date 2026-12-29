module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Strip.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Tail

/-! The end interval has vanishing price at every fixed lattice spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Strip

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder

variable {S : Finset Sweep.Site → ℝ} {M X a b : ℝ} {f g : ℝ → ℝ}

open Arm.Slot.Step

theorem terminal (hm : SiteBound S M) (hX : 0 < X)
    (hf : Smooth X f) (hg : Smooth X g) (hab : a < b) :
    bill S X f g a b ≤ (b-a) * (64*X*M) := by
  have hp := window_window hX
  have hx := window_slice hX hf.measurable hg.measurable a b
  have hc := (isCut hf.measurable hg.measurable a).measurable
  have hM : 0 ≤ M := (abs_nonneg _).trans (hm 0 ∅)
  have hu : slice X f g a b ⊆ strip (8*X) a (b+(b-a)) := by
    intro z hz
    exact ⟨hz.1.1.2,hz.2.1,hz.2.2.trans_lt (lt_add_of_pos_right b (sub_pos.mpr hab))⟩
  have hv := measureReal_mono (μ := volume) hu
    (window_strip (8*X) a (b+(b-a))).bounded.measure_lt_top.ne
  rw [strip_area (by positivity) (by linarith only [hab])] at hv
  rw [bill,fee_eq,Arm.Buffer.price]
  exact (add_le_add
    ((le_abs_self _).trans (increment hm hx ((inside hp hc).sdiff hx)))
    ((le_abs_self _).trans (increment hm hx ((outside hp hc).sdiff hx)))).trans
    (by linarith only [mul_le_mul_of_nonneg_right hv hM])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Strip
end
