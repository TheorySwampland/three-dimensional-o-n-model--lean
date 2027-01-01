module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Comparison
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Replace the observed centre by the opposite leg.
At the small transition also compare with the fixed centre,
using only the price on the narrower band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Diagonal

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Metric
variable {x y c : Point 2} {τ δ m n r v ε H A E J K h : ℝ}

open Equator.Quiet.Profile (codim)
open Source.Lattice (chartDecay chartDecay_pos)
open Optics (Constants)
variable {d : Point 2} {B G : ℝ}

namespace Comparison

variable (p : Comparison F w t s n v τ δ ε h B G H K)
include p

theorem translated (hy : y ≠ 0) (hu : ‖y‖ ≤ exp (2*n)) (hc : ‖y+c‖ ≤ h) :
    |observed F w t s c y - leg F w t s (-y) y| ≤
      sensorLoss w.u τ K h n * weight τ δ y := by
  obtain ⟨he,hd⟩ := p.open_near hu hc
  rw [observed,he,one_mul]
  have hx := hu.trans (exp_le_exp.mpr (by linarith only [p.range.wide] : 2*n ≤ 4*n))
  have hj : ‖c-(-y)‖ ≤ h := by rw [sub_neg_eq_add,add_comm c y]; exact hc
  have h₀ := p.broad.shift c hd (-y) (by simpa only [norm_neg] using hx)
    (hj.trans p.radius.2) y hy (hx.trans (le_mul_of_one_le_left (exp_pos _).le one_le_two))
  have h₁ := shape p.hole.1 p.local_power (p.far_power.2.trans (by norm_num)) hy p.width_pos hx
  have h₂ := rpow_le_rpow (norm_nonneg _) hj (by norm_num : (0:ℝ) ≤ 1/2)
  have hk := p.broad.positive
  have hs : 0 ≤ Single.shape w.u y := by have := p.hole.1; unfold Single.shape; positivity
  refine h₀.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h₁ hk) h₂
    (by positivity) (mul_nonneg hk (hs.trans h₁))).trans_eq ?_)
  unfold sensorLoss
  ring

theorem near (hy : y ≠ 0) (hu : ‖y‖ ≤ exp (-(n/8))) :
    |leg F w t s (-y) y - leg F w t s 0 y| ≤
      centerLoss w.u τ G n * weight τ δ y := by
  have he := hu.trans (exp_le_one_iff.mpr (by linarith only [p.range.wide] : -(n/8) ≤ 0))
  have hv : 1 ≤ exp v := by
    have hm := exp_le_exp.mp (p.range.band.1.trans p.range.band.2)
    exact one_le_exp (by linarith only [hm])
  have h₀ := p.narrow.shift (-y) (by simpa using he.trans hv)
    0 (by simpa using (exp_pos v).le) (by simpa using he) y hy ((he.trans hv).trans
      (le_mul_of_one_le_left (exp_pos _).le one_le_two))
  rw [sub_zero,norm_neg] at h₀
  have h₁ := shape_small p.hole.1 p.local_power hy he δ
  have h₂ := rpow_le_rpow (norm_nonneg _) hu (by norm_num : (0:ℝ) ≤ 1/2)
  rw [← exp_mul,show -(n/8)*(1/2:ℝ) = -(n/16) by ring] at h₂
  have hg := p.narrow.positive
  have hs : 0 ≤ Single.shape w.u y := by have := p.hole.1; unfold Single.shape; positivity
  refine h₀.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h₁ hg) h₂
    (by positivity) (mul_nonneg hg (hs.trans h₁))).trans_eq ?_)
  unfold centerLoss
  ring

end Comparison

end Diagonal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
