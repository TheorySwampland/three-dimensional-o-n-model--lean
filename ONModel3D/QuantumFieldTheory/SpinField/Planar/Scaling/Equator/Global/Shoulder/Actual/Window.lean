module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Actual.Data
import Mathlib.Tactic.Linarith

/-! Restrict the graph inside a slightly smaller rectangle. The observed
strip has its original strict inequalities along both boundaries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move

namespace Actual

variable {S : Finset Sweep.Site → ℝ} {R h K α : ℝ} {g : ℝ → ℝ}

namespace Data

variable (d : Data K R g)
include d

theorem window (hR : 0 < R) (h : ℝ) : Sweep.Window (band R h g) := by
  have hm : band R h g = band R h (profile R g) := by
    ext z
    exact and_congr_right_iff.mpr (fun hz => by
      rw [same (show |z.re| < 2*R by linarith only [hz,hR]) g])
  constructor
  · rw [hm]
    exact (isOpen_lt Complex.continuous_re.abs continuous_const).measurableSet.inter
      (measurableSet_lt ((continuous_abs.measurable).comp
        (Complex.continuous_im.measurable.sub
          (d.measurable_profile.comp Complex.continuous_re.measurable))) measurable_const)
  refine isBounded_iff_forall_norm_le.mpr ⟨R+(h*R+R/2),?_⟩
  rintro z ⟨hx,hy⟩
  have hg := d.height z.re (hx.trans (by linarith only [hR]))
  refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hx.le ?_)
  have ht := abs_sub_le z.im (g z.re) 0
  rw [sub_zero,sub_zero] at ht
  exact ht.trans (add_le_add hy.le hg)

theorem test (hR : 0 < R) (hh : 0 < h) :
    Test (1/32) h 0 (3*R/2) (2*R) (profile R g) (band R h g) := by
  refine ⟨d.window hR h,?_⟩
  rintro z ⟨hx,hy⟩
  rw [Complex.zero_re,sub_zero,same (show |z.re| < 2*R by linarith only [hx,hR])]
  exact ⟨by linarith only [hx,hR],by linarith only [hy,mul_pos hh hR]⟩

theorem subset (hR : 0 < R) (hh : h ≤ 1) :
    band R h g ⊆ box 0 (3*R/2) (2*(2*R)) := by
  rintro z ⟨hx,hy⟩
  rw [box,mem_ofPred_eq,Complex.zero_re,Complex.zero_im,sub_zero,sub_zero]
  refine ⟨by linarith only [hx,hR],?_⟩
  have ht := abs_sub_le z.im (g z.re) 0
  rw [sub_zero,sub_zero] at ht
  have hg := d.height z.re (hx.trans (by linarith only [hR]))
  linarith only [ht,hg,hy,hR,mul_le_of_le_one_left hR.le hh]

theorem restrict (hs : Submodular S) (he : ExteriorMonotone S)
    (hR : 0 < R) (hh : h ≤ 1) :
    fee S (box 0 (2*R) (8*R)) (band R h g) (lower g) ≤
      fee S (box 0 (3*R/2) (2*(2*R))) (band R h g) (lower (profile R g)) := by
  let P := box 0 (2*R) (8*R)
  have heq (z : ℂ) (hz : z ∈ P) : z ∈ lower g ↔ z ∈ lower (profile R g) := by
    have hz' : |z.re| < 2*R := by simpa only [Complex.zero_re,sub_zero] using hz.1
    change z.im < g z.re ↔ z.im < profile R g z.re
    rw [same hz']
  have hl : P ∩ lower g = P ∩ lower (profile R g) := by
    ext z
    exact and_congr_right_iff.mpr (heq z)
  have hu : P \ lower g = P \ lower (profile R g) := by
    ext z
    exact and_congr_right_iff.mpr fun h => not_congr (heq z h)
  change fee S P _ _ ≤ _
  rw [fee,hl,hu,← fee]
  refine localize hs he (window_box ..) (window_box ..) (d.window hR h)
    (d.window hR h) d.cut.measurable d.cut.measurable ?_ Subset.rfl ?_
    (fun _ _ _ => Iff.rfl)
  · exact fun _ hz => ⟨hz.1.trans_le (by linarith only [hR]),
      hz.2.trans_le (by linarith only [hR])⟩
  exact d.subset hR hh

end Data
end Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
