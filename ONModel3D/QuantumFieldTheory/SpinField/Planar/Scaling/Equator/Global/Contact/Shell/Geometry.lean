module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Graph.Roof
import Mathlib.Tactic.Linarith

/-! One interval of projected distances from the tangent line. A fixed
ratio close to one lets each half fit a single frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact

open Set MeasureTheory Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot
open Rim.Move (Pull)

namespace Shell

open Graph (patch center width)

variable {r d v : ℝ} {z : ℂ}

def ratio : ℝ := 99999/100000

theorem ratio_pos : 0 < ratio := by norm_num [ratio]
theorem ratio_lt : ratio < 1 := by norm_num [ratio]

def zone (r d : ℝ) := Shoulder.box (center r d) (width r d/64) (2*width r d)

theorem zone_pos (hr : 0 < r) (hd : 0 < d) (hu : d ≤ 24/25)
    (h : z ∈ zone r d) : 0 < z.re ∧ 0 < z.im := by
  have ht := mul_le_mul_of_nonneg_right hu hr.le
  have hp := mul_pos hd hr
  have hm := Graph.arc_lower hr
    (show |d*r| ≤ 99*r/100 by rw [abs_of_pos hp]; linarith only [ht,hr])
  change |z.re - d*r| < d*r/128/64 ∧ |z.im - Graph.arc r (d*r)| < 2*(d*r/128) at h
  exact ⟨by linarith only [(abs_lt.mp h.1).1,hp],
    by linarith only [(abs_lt.mp h.2).1,ht,hm,hr]⟩

theorem thin (hr : 0 < r) (hv : 0 < v) (hd : 0 < d) (hu : d ≤ 24/25)
    (hz : z ∈ band r v d (d*ratio)) :
    |z.re-(center r d).re| ≤ width r d/64 - 2*(1/2048)*width r d ∧
    |(|z.im| - patch r v d z.re)| ≤ 2560*(min v d)*width r d := by
  obtain ⟨hx,hx',hy,hy'⟩ := Slice.rise hr hz
  have hx₀ := (Slice.back_pos hz.1.1).le
  have hp := Graph.roof_gap hr hv.le (x := z.re)
    ⟨hx₀,by linarith only [hx',mul_le_mul_of_nonneg_right hu hr.le,hr]⟩
  constructor
  · change |z.re - d*r| ≤ d*r/128/64 - 2*(1/2048)*(d*r/128)
    rw [abs_of_neg (sub_neg.mpr hx')]
    unfold ratio at hx
    linarith only [hx,mul_pos hd hr]
  rw [patch,ite_eq_right hx'.not_ge,abs_of_nonneg (sub_nonneg.mpr hy)]
  have hm : min (z.re^2/r) (z.re*v) ≤ min v d*(d*r) := by
    rcases le_total v d with h|h
    · rw [min_eq_left h,mul_comm v]
      exact (min_le_right ..).trans (mul_le_mul_of_nonneg_right hx'.le hv.le)
    rw [min_eq_right h]
    apply (min_le_left ..).trans
    rw [div_le_iff₀ hr]
    linarith only [pow_le_pow_left₀ hx₀ hx'.le 2]
  unfold width
  linarith only [hp.2,hm,hy']

end Shell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact
end
