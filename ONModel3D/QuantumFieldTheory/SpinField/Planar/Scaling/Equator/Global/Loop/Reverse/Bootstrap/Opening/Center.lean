module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Opening.Leg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two rotated legs and one central displacement restore the circular
interface at a single pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Arm Arm.Slot Arm.Buffer Arm.Slot.Step Arm.Opening

variable {S : Finset Sweep.Site → ℝ} {r l s C d b : ℝ} {A B Z : Set ℂ}

theorem lean_price (g : Tilt s) (j : Side) (hu : s ≤ 1/16000000) (hr : 0 < r) (hc : 0 < C) (hd : 0 < d)
    (h : Narrow S C d (r/2)) (hm : StripEntropy S b) (he : ExteriorMonotone S)
    (hz : Sweep.Window Z) (ha : Sweep.Window A) (hb : Sweep.Window B)
    (ha' : A ⊆ Z) (hb' : B ⊆ Z)
    (hf : Leg.Fit r s (g.chart j ⁻¹' Z) (g.chart j ⁻¹' A) (g.chart j ⁻¹' B)) :
    toll S Z A B ≤ (256*C + 43520*b*d^2)*√s := by
  rw [← g.transfer j S hz ha hb]
  exact leg_price j hr g.positive hu hc hd h hm he
    (g.window j hz) (g.window j ha) (g.window j hb) (preimage_mono ha') (preimage_mono hb') hf

open Center

theorem center_price (hr : 0 < r) (hs : 0 < s) (hu : s ≤ 1/16000000) (hl : 7*s ≤ l)
    (hc : 0 < C) (hd : 0 < d) (hw : d ≤ s*r)
    (h : Narrow S C d (r/2)) (hm : StripEntropy S b) (he : ExteriorMonotone S) :
    toll S (patch r l) (start r l s) (home r l) ≤ (640*C + 87040*b*d^2)*√s := by
  have hu' : s ≤ 1/65536 := hu.trans (by norm_num)
  let g := Tilt.make hs hu'
  have ha : Center.first r l s ⊆ patch r l := first_in_patch hr hs hu' hl
  have hb : middle r l s ⊆ patch r l :=
    union_subset (inter_subset_left.trans inter_subset_left) (sdiff_subset.trans ha)
  have h₁ := lean_price g .east hu hr hc hd h hm he (window_patch ..) (Center.window_first ..)
    (window_middle ..) ha hb (g.fit .east hr hl (east ..))
  have h₂ := lean_price g .west hu hr hc hd h hm he (window_patch ..) (window_middle ..)
    (window_home ..) hb inter_subset_left (g.fit .west hr hl (west hr hs hu' l))
  have ht := test hr hs hu'
  have hx : d ≤ (board r s).R := by
    change d ≤ 8/5*s*r
    linarith only [hw,mul_pos hs hr]
  have hy : (board r s).R ≤ r/2 := by
    change 8/5*s*r ≤ _
    linarith only [mul_le_mul_of_nonneg_right hu hr.le,hr]
  have hratio : (board r s).e / (board r s).R = 80*s :=
    (div_eq_iff ht.width.ne').mpr (by simp only [board]; ring)
  have h₃ := (advance hr hs hu' hl hm.submod he).trans
    (h _ ht hx hy (hratio.trans_le (by linarith only [hu])))
  rw [hratio,sqrt_mul (by norm_num : (0:ℝ) ≤ 80)] at h₃
  rw [Opening.split S _ _ _ (Center.first r l s),
    Opening.split S _ (Center.first r l s) (home r l) (middle r l s)]
  have hq := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩ : √(80:ℝ) ≤ 9) (sqrt_nonneg s)) hc.le
  linarith only [h₁,h₂,h₃,hq,mul_pos hc (sqrt_pos.mpr hs)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap
end
