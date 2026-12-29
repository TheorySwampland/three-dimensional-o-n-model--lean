module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Opening.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bound on the entire prior cost from steps of relative height at
most one part in fifteen thousand. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Arm Arm.Slot Arm.Buffer Arm.Slot.Step Arm.Opening

variable {S : Finset Sweep.Site → ℝ} {r l s C d b : ℝ} {A B Z : Set ℂ}

theorem prior_cost (hr : 0 < r) (hs : 0 < s) (hu : s ≤ 1/16000000) (hl : 7*s ≤ l)
    (hc : 0 < C) (hd : 0 < d) (hw : d ≤ s*r)
    (h : ∀ F : Frame, Jump.Test F → d ≤ F.R → F.R ≤ r/2 → F.e/F.R ≤ 1/15000 →
      F.reading S ≤ C * √(F.e/F.R)) (hm : StripEntropy S b) (he : ExteriorMonotone S) (e : ℝ) :
    price S (prior r (s^2/4) e) (seam r e ∪ rest r (s^2/4) e) (cap r l) ≤
      (1000000*C + 1000000*b*d^2)*√s := by
  have hu' : s ≤ 1/65536 := hu.trans (by norm_num)
  have hx : s^2/4 ≤ 1/8 := by nlinarith only [hs,hu]
  have hp := prior_bound hm.submod hr hx l e
  have hq := (top_bound hr hs hu' hl hm.submod he e).trans (center_price hr hs hu hl hc hd hw h hm he)
  have hb : 0 ≤ b := (abs_nonneg _).trans (hm.site 0 ∅)
  linarith only [hp,hq,mul_pos hc (sqrt_pos.mpr hs),show 0 ≤ b*d^2*√s by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap
end
