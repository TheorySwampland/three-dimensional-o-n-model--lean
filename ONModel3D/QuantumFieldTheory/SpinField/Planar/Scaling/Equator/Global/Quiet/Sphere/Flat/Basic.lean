module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Cap
import Mathlib.Tactic.Linarith

/-! The rescaled cap windows include the zero-curvature parameter.
All windows in the closed unit parameter interval have one compact support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open Critical Real Set Metric
open QFTInfra.Foundation (Point radius)
open scoped ContDiff

def flatWeight (Δ s : ℝ) (x : Point 2) : ℝ :=
  (1+s*radius x^2/4)^(-(3-Δ)) * smoothTransition (1 - radius x^2 / (1+s*radius x^2/4))

variable {s : ℝ}

private theorem flatBase_pos (hs : 0 ≤ s) (x : Point 2) : 0 < 1+s*radius x^2/4 := by
  positivity

theorem flatWeight_nonneg (Δ : ℝ) (hs : 0 ≤ s) (x : Point 2) : 0 ≤ flatWeight Δ s x :=
  mul_nonneg (Real.rpow_nonneg (flatBase_pos hs x).le _) (smoothTransition.nonneg _)

theorem flatWeight_origin (Δ s : ℝ) : flatWeight Δ s 0 = 1 := by
  have h0 : radius (0 : Point 2) = 0 := by simp [QFTInfra.Foundation.radius]
  simp [flatWeight,h0,smoothTransition.one_of_one_le]

theorem flatWeight_smoothAt (Δ : ℝ) {z : ℝ × Point 2} (h : 0 < 1+z.1*radius z.2^2/4) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Point 2 => flatWeight Δ p.1 p.2) z := by
  let b (p : ℝ × Point 2) := 1+p.1*radius p.2^2/4
  have hρ : ContDiff ℝ ∞ (fun p : ℝ × Point 2 => radius p.2^2) :=
    smooth_radius.comp contDiff_snd
  have hb : ContDiff ℝ ∞ b := contDiff_const.add ((contDiff_fst.mul hρ).div_const 4)
  have hb' : b z ≠ 0 := h.ne'
  exact (hb.contDiffAt.rpow_const_of_ne hb').mul
    (smoothTransition.contDiff.contDiffAt.comp z
      (contDiffAt_const.sub (hρ.contDiffAt.div hb.contDiffAt hb')))

theorem smooth_flatWeight (Δ : ℝ) (hs : 0 ≤ s) : ContDiff ℝ ∞ (flatWeight Δ s) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (flatWeight_smoothAt Δ (z := (s,x)) (flatBase_pos hs x)).comp x
    (contDiffAt_const.prodMk contDiffAt_id)

theorem flatWeight_support (Δ : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    tsupport (flatWeight Δ s) ⊆ closedBall 0 2 := by
  apply closure_minimal ?_ isClosed_closedBall
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  refine (Collision.norm_le_radius x).trans (le_of_not_gt fun he => hx ?_)
  have hsq : (4:ℝ) ≤ radius x^2 := calc
    _ = (2:ℝ)^2 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (show 2 < radius x from he).le 2
  have hm := mul_le_mul_of_nonneg_right hs.2 (sq_nonneg (radius x))
  have hfrac : 1 ≤ radius x^2 / (1+s*radius x^2/4) :=
    (le_div_iff₀ (flatBase_pos hs.1 x)).mpr (by linarith only [hm,hsq])
  change flatWeight Δ s x = 0
  rw [flatWeight,smoothTransition.zero_of_nonpos (sub_nonpos.mpr hfrac),mul_zero]

theorem flatWeight_compact (Δ : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    HasCompactSupport (flatWeight Δ s) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (flatWeight_support Δ hs)

def flatTest (Δ : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : RealTest :=
  (flatWeight_compact Δ hs).toSchwartzMap (smooth_flatWeight Δ hs.1)

theorem flatTest_apply (Δ : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (x : Point 2) :
    flatTest Δ hs x = flatWeight Δ s x := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
