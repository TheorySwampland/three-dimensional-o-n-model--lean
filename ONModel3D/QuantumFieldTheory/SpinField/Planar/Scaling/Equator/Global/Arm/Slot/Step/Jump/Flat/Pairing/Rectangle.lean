module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Rectangle.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Base.Collar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Erase.Bound
import Mathlib.Tactic.Linarith

/-! The two redundancy terms have the same four widths at adjacent
depths. Their difference is controlled by the gap at the shortest
width, independently of the two outer arms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Slot (charge)

variable {S : Finset Sweep.Site → ℝ} {b R e l r H W M δ K : ℝ}

theorem rectangle_value (ht : TranslationInvariant S) (hw : 0 < W) (hm : W < M) (H : ℝ) :
    charge S (left W M H) (bottom W H) (right W M H) =
      stripCost S (M+W) H + stripCost S (W+M) H - stripCost S (W+W) H - stripCost S (M+M) H := by
  rw [Slot.charge_eq S (window_left ..) (window_bottom ..) (window_right ..),
    union_comm (left W M H),union_assoc,whole hm,left_lower hw hm,right_lower hw hm,
    ← lower_same W,← lower_same M]
  simp only [lower_average ht]

theorem rectangle (hs : StripEntropy S b) (hext : ExteriorDecay S)
    (hφ : Inner.FlipInvariant S) (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (hw : 0 < W) (hm : W < M) (he : 0 < e) (hδ : 0 < δ) :
    ∀ᶠ H : ℝ in atTop, charge S (left W M H) (bottom W H) (right W M H) -
      charge S (left W M (H+e)) (bottom W (H+e)) (right W M (H+e)) ≤
        4 * e * stripGap S (2*W) + δ := by
  have hM := hw.trans hm
  have h₁ := increment hs (add_pos hw hw) he
  have h₂ := increment hs (add_pos hM hM) he
  have h₃ := increment hs (add_pos hM hw) he
  have h₄ := increment hs (add_pos hw hM) he
  have hl := ((h₁.add h₂).sub (h₃.add h₄))
  have hb : e * stripRate S (W+W) + e * stripRate S (M+M) -
      (e * stripRate S (M+W) + e * stripRate S (W+M)) ≤ 4 * e * stripGap S (2*W) := by
    have hp := hs.monotone (mem_Ioi.mpr (add_pos hw hw)) (mem_Ioi.mpr (add_pos hM hw))
      (add_le_add hm.le le_rfl)
    have hq := Erase.ceiling hs hext hφ hK hh (add_pos hM hM)
    have hv := Erase.ceiling hs hext hφ hK hh (add_pos hw hw)
    rw [stripGap,two_mul W,add_comm W M]
    linarith only [mul_le_mul_of_nonneg_left hp he.le,mul_le_mul_of_nonneg_left hq he.le,
      mul_le_mul_of_nonneg_left hv he.le]
  filter_upwards [hl.eventually (gt_mem_nhds (hb.trans_lt (lt_add_of_pos_right _ hδ)))]
    with H h
  rw [rectangle_value hs.translate hw hm,rectangle_value hs.translate hw hm]
  linarith only [show _ < _ from h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing
end
