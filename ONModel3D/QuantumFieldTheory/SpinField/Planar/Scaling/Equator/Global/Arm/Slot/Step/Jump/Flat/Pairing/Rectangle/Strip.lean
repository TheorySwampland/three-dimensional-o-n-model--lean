module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Base.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Depth.Secant
import Mathlib.Tactic.Linarith

/-! A fixed increase of depth has the limiting price given by the strip
rate. The comparison uses secants only at strictly positive depths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Slot (charge)

variable {S : Finset Sweep.Site → ℝ} {b R e l r H W M δ K : ℝ}

theorem lower_average (ht : TranslationInvariant S) (l r H : ℝ) :
    average S (lower l r H) = stripCost S (l+r) H := by
  rw [Depth.transpose ht,show H = 0 - -H by ring,← average_band ht]
  apply average_translate ht (window_band ..) (window_lower ..) (Complex.mk l 0)
  intro z
  simp only [lower,mem_ofPred_eq,mem_band,Complex.add_im,Complex.add_re,zero_add,zero_sub,neg_neg]
  constructor
  · rintro ⟨hx,hy,hu,hv⟩
    exact ⟨hu,hv,by linarith only [hx],by linarith only [hy]⟩
  rintro ⟨hu,hv,hx,hy⟩
  exact ⟨by linarith only [hx],by linarith only [hy],hu,hv⟩

theorem increment (hs : StripEntropy S b) (hw : 0 < W) (he : 0 < e) :
    Tendsto (fun H : ℝ => stripCost S W (H+e) - stripCost S W H)
      atTop (𝓝 (e * stripRate S W)) := by
  let f := stripCost S W
  have hc : ConcaveOn ℝ (Ioi 0) f := Depth.concave hs W
  have ht := hs.tendsto_rate hw.le
  have ht' : Tendsto (fun H : ℝ => _root_.slope f H (H+e)) atTop (𝓝 (stripRate S W)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (tendsto_slope_atTop ht 1) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
      refine le_of_tendsto (tendsto_slope_atTop ht H) ?_
      filter_upwards [eventually_ge_atTop (H+e)] with y hy
      exact hc.antitoneOn_slope_gt hH ⟨add_pos hH he,lt_add_of_pos_right H he⟩
        ⟨(add_pos hH he).trans_le hy,(lt_add_of_pos_right H he).trans_le hy⟩ hy
    filter_upwards [eventually_gt_atTop (1:ℝ)] with H hH
    have hi := lt_add_of_pos_right H he
    have h := hc.antitoneOn_slope_lt ((zero_lt_one.trans hH).trans hi)
      ⟨zero_lt_one,hH.trans hi⟩ ⟨zero_lt_one.trans hH,hi⟩ hH.le
    rw [slope_comm f (H+e) H,slope_comm f (H+e) 1] at h
    exact h.trans (hc.antitoneOn_slope_gt zero_lt_one
      ⟨zero_lt_one.trans hH,hH⟩ ⟨(zero_lt_one.trans hH).trans hi,hH.trans hi⟩ hi.le)
  refine (ht'.const_mul e).congr fun H => ?_
  rw [slope_def_field,add_sub_cancel_left,mul_div_cancel₀ _ he.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing
end
