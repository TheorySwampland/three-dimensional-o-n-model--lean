module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Side.Turn
import Mathlib.Tactic.Linarith

/-! Two lateral extensions of the upper observation. Only the erosion
depth tends to infinity. Both lateral widths stay fixed during the
comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Slot (charge)

variable {S : Finset Sweep.Site → ℝ} {b R e l r H W M δ K : ℝ}

theorem side_one (hs : StripEntropy S b) (hext : ExteriorDecay S) (hφ : Inner.FlipInvariant S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K) (hr : 0 < R) (hl : R < l)
    (hm : 6*R/5 < M) (he : 0 < e) (hδ : 0 < δ) :
    ∀ᶠ H : ℝ in atTop, north S R e l (6*R/5) H - north S R e l M H ≤
      2 * e * Erase.tail S (R/10) + δ := by
  have hd := Erase.deep hs hext hφ hK hh
    (show R/10 < l+11*R/10 by linarith only [hr,hl]) (show 0 < R/10 by positivity)
    (show R/10 ≤ M-11*R/10 by linarith only [hm]) he δ hδ
  have ht : Tendsto (fun H : ℝ => H-e) atTop atTop :=
    tendsto_atTop.mpr fun x => (eventually_ge_atTop (x+e)).mono fun _ hx =>
      le_sub_iff_add_le.mpr hx
  filter_upwards [ht.eventually hd,eventually_gt_atTop e] with H hi hH
  exact (side_erase hs hφ hr hl hm he hH).trans hi

theorem side (hs : StripEntropy S b) (hext : ExteriorDecay S) (hφ : Inner.FlipInvariant S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K) (hr : 0 < R)
    (hm : 6*R/5 < M) (he : 0 < e) (hδ : 0 < δ) :
    ∀ᶠ H : ℝ in atTop, north S R e (6*R/5) (6*R/5) H - north S R e M M H ≤
      4 * e * Erase.tail S (R/10) + δ := by
  have hw : R < 6*R/5 := by linarith only [hr]
  filter_upwards [side_one hs hext hφ hK hh hr hw hm he (half_pos hδ),
    side_one hs hext hφ hK hh hr (hw.trans hm) hm he (half_pos hδ)] with H h₁ h₂
  rw [north_swap hφ hs.translate R e (6*R/5) M H] at h₁
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing
end
