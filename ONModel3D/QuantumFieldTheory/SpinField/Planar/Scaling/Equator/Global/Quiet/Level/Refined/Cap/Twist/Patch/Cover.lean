module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Patch.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Sweep.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every point lost when clipping the sweep lies in one of two
small disks. The centers may slide independently to match the two
actual radii of the old angular prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Patch

open Set Metric Real
open scoped ComplexConjugate
variable {e z y a b : ℂ} {s R p q u w r d t σ : ℝ}

variable {S : Set ℂ}

theorem slide (he : ‖e‖ = 1) (hR : R ∈ Icc (1:ℝ) (1+d)) : dist (R • e) e ≤ d := by
  rw [dist_eq_norm,show R • e - e = (R-1) • e by rw [sub_smul,one_smul],norm_smul,he,mul_one,
    Real.norm_of_nonneg (sub_nonneg.mpr hR.1)]
  linarith only [hR.2]

theorem locate (he : ‖e‖ = 1) (hr : r ∈ Ioc (0:ℝ) 1) (hd : d ∈ Ioc (0:ℝ) 1)
    (hz : ‖z‖ ∈ Icc (1:ℝ) (1+d)) (hw : dist z e ∈ Icc (r-d) r)
    (hσ : (z * conj e).im = σ * |(z * conj e).im|) (ha : |σ| = 1)
    (hR : R ∈ Icc (1:ℝ) (1+d)) : dist z (R • point e r σ) < 1000*d := by
  obtain ⟨h₁,h₂⟩ := proximity he hr hd hz hw
  have hi : |(z*conj e).im - σ*height r| ≤ 16*d := by
    conv_lhs => arg 1; lhs; rw [hσ]
    rw [← mul_sub,abs_mul,ha,one_mul]
    exact h₂
  have hs : dist z (point e r σ) ≤ 19*d := by
    rw [← distance he,dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re,Complex.sub_im,(coordinates he r σ).1,(coordinates he r σ).2]
    linarith only [h₁,hi]
  linarith only [hs,dist_triangle_right z (R • point e r σ) (point e r σ),
    slide (unit he hr ha) hR,hd.1]

theorem cover (he : ‖e‖ = 1) (hr : r ∈ Ioc (0:ℝ) 1) (hd : d ∈ Ioc (0:ℝ) 1)
    (hp : p ∈ Icc (1:ℝ) (1+d)) (hq : q ∈ Icc (1:ℝ) (1+d))
    (hS : S ⊆ ball 0 (1+d)) :
    S ⊆ Sweep.retained S e r d ∪ ball (p • point e r 1) (1000*d) ∪
      ball (q • point e r (-1)) (1000*d) := by
  intro z hz
  by_cases ha : z ∈ ball (0:ℂ) 1
  · exact .inl (.inl ⟨hz,.inl (.inl ha)⟩)
  by_cases hb : z ∈ ball e (r-d)
  · exact .inl (.inl ⟨hz,.inl (.inr hb)⟩)
  by_cases hc : z ∈ closedBall e r
  · have ht : ‖z‖ ∈ Icc (1:ℝ) (1+d) :=
      ⟨le_of_not_gt (fun h => ha (mem_ball_zero_iff.mpr h)),(mem_ball_zero_iff.mp (hS hz)).le⟩
    have hv : dist z e ∈ Icc (r-d) r :=
      ⟨le_of_not_gt (fun h => hb (mem_ball.mpr h)),mem_closedBall.mp hc⟩
    rcases le_total 0 (z*conj e).im with h|h
    · exact .inl (.inr (mem_ball.mpr (locate he hr hd ht hv
        (by rw [abs_of_nonneg h,one_mul]) (by norm_num) hp)))
    exact .inr (mem_ball.mpr (locate he hr hd ht hv
      (by rw [abs_of_nonpos h,neg_one_mul,neg_neg]) (by norm_num) hq))
  exact .inl (.inl ⟨hz,.inr hc⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Patch
end
