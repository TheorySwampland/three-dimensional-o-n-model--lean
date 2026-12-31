module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In the physical frame the first planar coordinate points
outwards. Translating the complement a short distance along it
places the entire closed frame strictly above the patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Metric Real Set Biarc Filter
open scoped RealInnerProductSpace Topology

namespace Support

variable {p : Support} {z : ℂ} {s : ℝ}

structure Upright (p : Support) : Prop where
  normal : 1/2 ≤ p.pole 1
  bend : |p.cut+p.pole 0| ≤ 100

theorem physical (p : Support) (z : ℂ) :
    p.score (stereo z)*(4+‖z‖^2) =
      (p.cut+p.pole 0)*‖z‖^2 + 4*(p.cut-p.pole 0) - 4*p.pole 1*z.re - 4*p.pole 2*z.im := by
  rw [score,stereo_inner,sub_mul,div_mul_cancel₀ _ (by positivity)]
  ring

theorem rise_eq (p : Support) (z : ℂ) (s : ℝ) :
    p.score (stereo (z+s • (1:ℂ)))*(4+‖z+s • (1:ℂ)‖^2) =
      p.score (stereo z)*(4+‖z‖^2) + s*((p.cut+p.pole 0)*(2*z.re+s)-4*p.pole 1) := by
  rw [physical,physical]
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.smul_re,Complex.smul_im,Complex.one_re,Complex.one_im,smul_eq_mul]
  ring

theorem Upright.rise (h : p.Upright) (hz : ‖z‖ ≤ 1/1000)
    (hs : s ∈ Ioc (0:ℝ) (1/1000)) (hn : stereo z ∉ p.lower) :
    stereo (z+s • (1:ℂ)) ∈ p.reverse.lower := by
  have ha := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
  have hh : |2*z.re+s| ≤ 3/1000 :=
    abs_le.mpr ⟨by linarith only [ha.1,hs.1],by linarith only [ha.2,hs.2]⟩
  have hm := mul_le_mul h.bend hh (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hm
  have hi : (p.cut+p.pole 0)*(2*z.re+s)-4*p.pole 1 < 0 := by
    linarith only [h.normal,(abs_le.mp hm).2]
  have hl : p.score (stereo z) ≤ 0 := le_of_not_gt hn
  rw [mem_reverse]
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 4+‖z+s • (1:ℂ)‖^2)
  rw [zero_mul,rise_eq]
  exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg hl (by positivity))
    (mul_neg_of_pos_of_neg hs.1 hi)

end Support

namespace Patch

variable {p : Patch} {z : ℂ} {s r : ℝ}

structure Upright (p : Patch) : Prop where
  floor : p.floor.Upright
  roof : p.roof.Upright
  left : p.left.Upright
  right : p.right.Upright

theorem Upright.rise (h : p.Upright) (hz : ‖z‖ ≤ 1/1000)
    (hs : s ∈ Ioc (0:ℝ) (1/1000)) (hn : stereo z ∉ p.below) :
    stereo (z+s • (1:ℂ)) ∈ p.above := by
  refine ⟨h.floor.rise hz hs (fun hh => hn (.inl hh)),?_⟩
  by_cases hr : stereo z ∈ p.roof.lower
  · right
    by_cases hl : stereo z ∈ p.left.lower
    · exact .inr (h.right.rise hz hs fun hh => hn (.inr ⟨hr,hl,hh⟩))
    exact .inl (h.left.rise hz hs hl)
  exact .inl (h.roof.rise hz hs hr)

theorem Upright.push (h : p.Upright) (hr : r ∈ Ioc (0:ℝ) (1/1000)) :
    Push (stereo ⁻¹' p.below) (ball 0 r) ((stereo ⁻¹' p.above) ∩ ball 0 (2*r)) := by
  refine ⟨1,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds hr.1)] with s hs ht
  have h₀ : 0 < s := hs
  have h₁ : s < r := ht
  intro z hz hn
  have hi := mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hz)
  refine ⟨h.rise (hi.trans hr.2) ⟨h₀,h₁.le.trans hr.2⟩ hn,mem_ball_zero_iff.mpr ?_⟩
  have hh := norm_add_le z (s • (1:ℂ))
  rw [norm_smul,Real.norm_of_nonneg h₀.le,norm_one,mul_one] at hh
  linarith only [hh,h₁,hi]

theorem Upright.above_nonempty (h : p.Upright) (hr : r ∈ Ioc (0:ℝ) (1/1000))
    (hz : ‖z‖ ≤ r) (hn : stereo z ∉ p.below) :
    ((stereo ⁻¹' p.above) ∩ ball 0 (2*r)).Nonempty := by
  have hs : r/2 ∈ Ioc (0:ℝ) (1/1000) :=
    ⟨half_pos hr.1,(half_lt_self hr.1).le.trans hr.2⟩
  refine ⟨z+(r/2) • (1:ℂ),h.rise (hz.trans hr.2) hs hn,mem_ball_zero_iff.mpr ?_⟩
  have hh := norm_add_le z ((r/2) • (1:ℂ))
  rw [norm_smul,Real.norm_of_nonneg hs.1.le,norm_one,mul_one] at hh
  linarith only [hh,hz,hr.1]

end Patch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
