module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Rise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A short vertical displacement into the opposite side works
simultaneously for all four supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long

open Real Set Metric Biarc Pivot Filter
open scoped Topology

variable {c a s w p m t r l : ℝ} {z : ℂ}

theorem rise_eq (a b : ℝ) (z : ℂ) (t : ℝ) :
    (wall a b).score (stereo (z+t • Complex.I))*(4+‖z+t • Complex.I‖^2) =
      (wall a b).score (stereo z)*(4+‖z‖^2) + t*(a*(2*z.im+t)-4) := by
  rw [Support.physical,Support.physical]
  simp only [wall,triple_zero,triple_one,triple_two,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
    Complex.I_re,Complex.I_im,smul_eq_mul]
  ring

theorem rise {b : ℝ} (ha : |a| ≤ 1/10) (hz : ‖z‖ ≤ 4) (ht : t ∈ Ioc (0:ℝ) 1)
    (hn : stereo z ∉ (wall a b).lower) :
    stereo (z+t • Complex.I) ∈ (wall a b).reverse.lower := by
  have hi := abs_le.mp ((Complex.abs_im_le_norm z).trans hz)
  have hh : |2*z.im+t| ≤ 9 :=
    abs_le.mpr ⟨by linarith only [hi.1,ht.1],by linarith only [hi.2,ht.2]⟩
  have hm := mul_le_mul ha hh (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hm
  have hl : (wall a b).score (stereo z) ≤ 0 := le_of_not_gt hn
  rw [Support.mem_reverse]
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 4+‖z+t • Complex.I‖^2)
  rw [zero_mul,rise_eq]
  exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg hl (by positivity))
    (mul_neg_of_pos_of_neg ht.1 (by linarith only [(abs_le.mp hm).2]))

namespace Size

variable (h : Size c a s w p m)
include h

theorem ascend (hz : ‖z‖ ≤ 4) (ht : t ∈ Ioc (0:ℝ) 1)
    (hn : stereo z ∉ (patch l r w m).below) :
    stereo (z+t • Complex.I) ∈ (patch l r w m).above := by
  have hm : |m| ≤ 1/10 := by rw [abs_of_pos h.rising]; linarith only [h.flat]
  refine ⟨rise (a := 0) (by norm_num) hz ht (fun hh => hn (.inl hh)),?_⟩
  by_cases hr : stereo z ∈ (patch l r w m).roof.lower
  · right
    by_cases hl : stereo z ∈ (patch l r w m).left.lower
    · exact .inr (rise (a := -m) (by rwa [abs_neg]) hz ht fun hh => hn (.inr ⟨hr,hl,hh⟩))
    exact .inl (rise hm hz ht hl)
  exact .inl (rise (a := 0) (by norm_num) hz ht hr)

theorem wide (hz : ‖z-(c:ℂ)‖ ≤ 100*radius a s) (ht : t ∈ Ioc 0 (radius a s)) :
    z+t • Complex.I ∈ ball (c:ℂ) (200*radius a s) := by
  rw [mem_ball,dist_eq_norm,add_sub_right_comm]
  have hh := norm_add_le (z-(c:ℂ)) (t • Complex.I)
  rw [norm_smul,Real.norm_of_nonneg ht.1.le,Complex.norm_I,mul_one] at hh
  linarith only [hh,hz,ht.2,h.positive]

theorem push (l r : ℝ) : Pivot.Push (profile l r w m) (ball (c:ℂ) (100*radius a s))
    ((stereo ⁻¹' (patch l r w m).above) ∩ ball (c:ℂ) (200*radius a s)) := by
  refine ⟨Complex.I,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds h.positive)] with t ht hu
  have hp : 0 < t := ht
  have hj : t < radius a s := hu
  intro z hz hn
  have hi := mem_closedBall.mp (closure_ball_subset_closedBall hz)
  rw [dist_eq_norm] at hi
  have hh := norm_sub_le_norm_sub_add_norm_sub z (c:ℂ) 0
  rw [sub_zero,sub_zero,Complex.norm_real,Real.norm_of_nonneg
    (zero_le_one.trans h.center_bound.1)] at hh
  exact ⟨h.ascend (by linarith only [hh,hi,h.short,h.center_bound.2])
    ⟨hp,by linarith only [hj,h.short]⟩ hn,h.wide hi ⟨hp,hj.le⟩⟩

theorem other (l r : ℝ) :
    ((stereo ⁻¹' (patch l r w m).above) ∩ ball (c:ℂ) (200*radius a s)).Nonempty := by
  let z := (c:ℂ)+radius a s • Complex.I
  have hx : z.re = c := by simp [z]
  have hy : z.im = radius a s := by simp [z]
  refine ⟨z,?_,h.wide (z := (c:ℂ)) (by rw [sub_self,norm_zero]; linarith only [h.positive])
    ⟨h.positive,le_rfl⟩⟩
  rw [mem_preimage,mem_above]
  have hh : w*z.re < z.im := by
    rw [hx,hy,radius]
    linarith only [mul_le_mul_of_nonneg_left h.center_bound.2 h.thickness.le,
      h.width,h.span.1,h.depth.1]
  have hu : w*stereo z 1 < stereo z 2 := by
    rw [stereo_two,stereo_one,← mul_div_assoc,div_lt_div_iff_of_pos_right (by positivity)]
    linarith only [hh]
  refine ⟨?_,.inl hu⟩
  rw [stereo_two,hy]
  exact div_pos (mul_pos (by norm_num) h.positive) (by positivity)

end Size
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long
end
