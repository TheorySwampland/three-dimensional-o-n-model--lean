module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Path.Front
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! As the angle increases, the far endpoint of the first arm moves left
and up. Each height on the second arm therefore moves strictly left. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Path

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Incidence (Profile region)

variable {H p q t u y b N l : ℝ}

theorem bend_angles (hb : b ∈ Ioc (0:ℝ) (1/100)) (ht : t ∈ Icc (1/10:ℝ) (1/5)) :
    0 < b ∧ b < t ∧ t < π/2 :=
  ⟨hb.1,by linarith only [hb.2,ht.1],by linarith only [ht.2,pi_gt_three]⟩

theorem bend_strict (hb : b ∈ Ioc (0:ℝ) (1/100)) (hN : 0 < N) (hy : 0 < y) :
    StrictAntiOn (fun t => bend b N t y) (Icc (1/10:ℝ) (1/5)) := by
  intro t ht u hu htu
  obtain ⟨_,hbt,ht'⟩ := bend_angles hb ht
  obtain ⟨_,hbu,hu'⟩ := bend_angles hb hu
  have ht₀ := hb.1.trans hbt
  have hu₀ := hb.1.trans hbu
  have htπ := ht'.trans (half_lt_self pi_pos)
  have huπ := hu'.trans (half_lt_self pi_pos)
  have hc := straight_strict ht₀ huπ hy (left_mem_Icc.mpr htu.le)
    (right_mem_Icc.mpr htu.le) htu
  have hh : 0 < sin (u-b) := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hbu)
    ((sub_lt_self _ hb.1).trans huπ)
  have hh' := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hbt) ((sub_lt_self _ hb.1).trans htπ)
  change bend b N u y < bend b N t y
  by_cases hx : y ≤ N*sin u
  · rw [bend_eq_straight hb.1 hbu huπ hy hx]
    exact hc.trans_le (le_max_left _ _)
  have hs := strictMonoOn_sin
    (show t ∈ Icc (-(π/2)) (π/2) from ⟨by linarith only [ht₀,pi_pos],ht'.le⟩)
    (show u ∈ Icc (-(π/2)) (π/2) from ⟨by linarith only [hu₀,pi_pos],hu'.le⟩) htu
  have he := mul_lt_mul_of_pos_left (cos_lt_cos_of_nonneg_of_le_pi ht₀.le huπ.le htu) hN
  have hf : cot (u-b) ≤ cot (t-b) := by
    have hp : t-b < u-b := by linarith only [htu]
    simpa only [straight,one_mul] using (straight_strict (sub_pos.mpr hbt)
      ((sub_lt_self _ hb.1).trans huπ) zero_lt_one
      (left_mem_Icc.mpr hp.le) (right_mem_Icc.mpr hp.le) hp).le
  have hg := div_nonneg (cos_pos_of_mem_Ioo
    (show t-b ∈ Ioo (-(π/2)) (π/2) from
      ⟨by linarith only [hbt,pi_pos],(sub_lt_self _ hb.1).trans ht'⟩)).le hh'.le
  rw [← cot_eq_cos_div_sin] at hg
  have htail := mul_le_mul hf
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hs.le hN.le) y)
    (sub_nonneg.mpr (le_of_not_ge hx)) hg
  unfold bend
  refine max_lt (hc.trans_le (le_max_left _ _)) ?_
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  rw [outgoing_eq hh,outgoing_eq hh']
  rw [mul_comm (cot _),mul_comm (cot _)] at htail
  exact add_lt_add_of_lt_of_le he htail

theorem bend_motion (hb : b ∈ Ioc (0:ℝ) (1/100)) (hN : 0 < N) (hp : 1/10 ≤ p)
    (hpq : p ≤ q) (hq : q ≤ 1/5) (H : ℝ) : Motion H p q (bend b N) := by
  have hsub := Icc_subset_Icc hp hq
  refine ⟨hpq,fun t _ => bend_profile H b N t,?_,fun _ hy => (bend_strict hb hN hy.1).mono hsub⟩
  intro y hy
  have hu : ContinuousOn (fun t => y*cot t) (Icc p q) :=
    (straight_motion (by linarith only [hp]) hpq
      (by linarith only [hq,pi_gt_three]) H).continuous y hy
  refine hu.sup ?_
  have hd : Continuous (fun t => t-b) := continuous_id.sub continuous_const
  exact ((continuous_const.mul (continuous_cos.comp hd)).sub continuous_const).continuousOn.div
    (continuous_sin.comp hd).continuousOn (by
      intro t ht
      obtain ⟨h₀,h₁,h₂⟩ := bend_angles hb (hsub ht)
      exact (sin_pos_of_pos_of_lt_pi (sub_pos.mpr h₁) ((sub_lt_self _ h₀).trans
        (h₂.trans (half_lt_self pi_pos)))).ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Path
end
