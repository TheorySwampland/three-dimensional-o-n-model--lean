module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Pose.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Erase.Bound
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! In the aligned chart a disk reaching neither endpoint sees only the straight edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Cap

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Inner.Polygon Shoulder.Corner

variable {S : Finset Sweep.Site → ℝ} {b L r w t e d K : ℝ}

theorem measurable_H (S : Finset Sweep.Site → ℝ) (b r t : ℝ) :
    Measurable (Function.uncurry (fun N l => Pose.H S b r N t l)) := by
  have hm : MeasurableSet {p : (ℝ × ℝ) × ℂ | p.2 ∈ Pose.body b p.1.1 t r} := by
    have hx : Measurable (fun p : (ℝ × ℝ) × ℂ => p.2.re) :=
      Complex.measurable_re.comp measurable_snd
    have hy : Measurable (fun p : (ℝ × ℝ) × ℂ => p.2.im) :=
      Complex.measurable_im.comp measurable_snd
    have hn : Measurable (fun p : (ℝ × ℝ) × ℂ => p.1.1) := measurable_fst.comp measurable_fst
    exact (measurableSet_lt (measurable_const.sub (hy.const_mul _)) hx).inter
      (((measurableSet_lt hy measurable_const).union
        ((measurableSet_lt hy (hx.mul_const _)).inter
          (measurableSet_lt ((hy.mul_const _).sub (hx.mul_const _))
            (hn.mul_const _)))).inter (hy (measurableSet_singleton (0:ℝ)).compl))
  have hz : Measurable (fun u : ℝ × ℝ => Path.ray t u.2) :=
    Complex.measurableEquivRealProd.symm.measurable.comp
      ((measurable_snd.mul_const _).prodMk (measurable_snd.mul_const _))
  exact measurable_inside S (K := fun u : ℝ × ℝ => Pose.body b u.1 t r) hm hz

theorem chart_small (hs : StripEntropy S b) (he : ExteriorDecay S)
    (hr : 0 < r) {b' : ℝ} (hb : b' ∈ Ioc (0:ℝ) (1/100)) (ht : t ∈ Icc (1/10:ℝ) (1/5))
    {N v : ℝ} (hv : v ∈ Ioo 0 N) :
    |rootCost S (Pose.chart b' N t r) (Complex.mk v 0)| ≤ Erase.B S (min v (N-v)/2) := by
  have hp : t < π/2 := by linarith only [Real.pi_gt_three,ht.2]
  have hq : 0 < t := by linarith only [ht.1]
  have hb' : b' < π/2 := by linarith only [Real.pi_gt_three,hb.2]
  have ht₀ := tan_pos_of_pos_of_lt_pi_div_two hq hp
  have hb₀ := tan_pos_of_pos_of_lt_pi_div_two hb.1 hb'
  have hcos := cos_pos_of_mem_Ioo (show t-b' ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [hb.2,ht.1,pi_gt_three],by linarith only [hp,hb.1]⟩)
  have hc := cos_pos_of_mem_Ioo (show b' ∈ Ioo (-(π/2)) (π/2) from
    ⟨(neg_lt_zero.mpr pi_div_two_pos).trans hb.1,hb'⟩)
  have hsin := sin_pos_of_pos_of_lt_pi hb.1 (hb'.trans (half_lt_self pi_pos))
  have hpos (w : ℂ) (hw : w ∈ Step.halfDisk (min v (N-v)/2)) :
      0 < w.re+v ∧ w.re+v < N ∧ w.im < 0 := by
    have ha : ‖w‖ < min v (N-v)/2 := by
      simpa only [Metric.mem_ball,dist_zero_right] using hw.1
    have h' := abs_lt.mp ((Complex.abs_re_le_norm w).trans_lt ha)
    exact ⟨by linarith only [h'.1,min_le_left v (N-v),hv.1],
      by linarith only [h'.2,min_le_right v (N-v),hv.2],hw.2⟩
  refine lower_half_abs hs.submod hs.site he (Pose.measurable_chart ..) 1 ?_ ?_
  · rintro w hw
    obtain ⟨hx,hy,hz⟩ := hpos w hw
    have hi := mul_pos hx hc
    have hj := mul_neg_of_neg_of_pos hz hsin
    have hk := mul_pos (sub_pos.mpr hy) hb₀
    have ha : rotation 1 w = w := by simp
    rw [ha]
    change -r*cos (t-b') < (w.re+v)*cos b' - (w.im+0)*sin b' ∧
      w.im+0 < max 0 (-(w.re+v)*tan t) ∧ w.im+0 < (N-(w.re+v))*tan b'
    rw [add_zero]
    exact ⟨(mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr) hcos).trans
      (sub_pos.mpr (hj.trans hi)),hz.trans_le (le_max_left _ _),hz.trans hk⟩
  intro w hw h
  have ha : rotation (-1) w = -w := by simp [rotation_apply]
  rw [ha] at h
  have hx : 0 < -w.re+v := by
    have ha : ‖w‖ < min v (N-v)/2 := by
      simpa only [Metric.mem_ball,dist_zero_right] using hw.1
    linarith only [(Complex.re_le_norm w).trans_lt ha,min_le_left v (N-v),hv.1]
  have hh := h.2.1
  change -w.im + 0 < max 0 (-(-w.re+v)*tan t) at hh
  rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.le) ht₀.le)] at hh
  exact (neg_pos.mpr (show w.im < 0 from hw.2)).not_ge (by linarith only [hh])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Cap
end
