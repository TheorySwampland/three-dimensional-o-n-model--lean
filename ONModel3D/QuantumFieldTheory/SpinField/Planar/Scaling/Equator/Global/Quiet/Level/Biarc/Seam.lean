module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Bracket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Face
import Mathlib.Tactic.LinearCombination

/-! Spherical plane sections are removable, including the sections
through the omitted point. The same holds for the rims of the two
cuts used at a moving junction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc

open Set Real
open Corner (Rotations)
open Refined.Cell (Seam rim_union rim_inter)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H}

variable (hM : Seamless (planeNet G.net)) (hr : Rotations G ξ)

include hM hr in
theorem spherical {x : Space} (hx : x ≠ 0) (a : ℝ) :
    Seam (planeNet G.net) {z : ℂ | ⟪x,stereo z⟫ = a} := by
  have he {z : ℂ} (hz : ⟪x,stereo z⟫ = a) :
      (x 0+a)*‖z‖^2 + (-4*x 1)*z.re + (-4*x 2)*z.im + (4*a-4*x 0) = 0 := by
    rw [stereo_inner,div_eq_iff (by positivity)] at hz
    linear_combination -hz
  have hc : IsClosed {z : ℂ | ⟪x,stereo z⟫ = a} :=
    isClosed_eq (continuous_const.inner stereo_continuous) continuous_const
  by_cases h : x 0+a = 0
  · by_cases hu : x 1 ≠ 0 ∨ x 2 ≠ 0
    · refine (line hM hr hu (a-x 0)).mono hM (fun z hz => ?_) hc
      have ht := he hz
      rw [h,zero_mul] at ht
      change x 1*z.re+x 2*z.im = a-x 0
      linarith only [ht]
    push Not at hu
    refine (Seam.empty (planeNet G.net)).mono hM (fun z hz => ?_) hc
    have ht := he hz
    rw [h,hu.1,hu.2] at ht
    exact (hx (space_ext (by change x 0 = 0; linarith only [ht,h]) hu.1 hu.2)).elim
  exact (quadratic_seam (M := planeNet G.net) hM h (-4*x 1) (-4*x 2) (4*a-4*x 0)).mono hM (fun _ hz => he hz) hc

namespace Frame

variable (f : Frame)

include hM hr

theorem chord_seam (w : ℝ) : Seam (planeNet G.net) {z : ℂ | ‖stereo z - f.base‖ = w} := by
  refine (spherical hM hr (norm_ne_zero_iff.mp (f.norm_base.trans_ne one_ne_zero))
    (1-w^2/2)).mono hM ?_ (isClosed_eq (stereo_continuous.sub continuous_const).norm continuous_const)
  intro z hz
  have h := chord f.norm_base (stereo_unit z)
  rw [show ‖stereo z - f.base‖ = w from hz] at h
  change ⟪f.base,stereo z⟫ = 1-w^2/2
  linarith only [h]

theorem disk_rim (w : ℝ) : Seam (planeNet G.net) (frontier (f.disk w)) :=
  (f.chord_seam hM hr w).mono hM
    (frontier_lt_subset_eq (stereo_continuous.sub continuous_const).norm continuous_const)
    isClosed_frontier

theorem outside_rim (w : ℝ) : Seam (planeNet G.net) (frontier (f.outside w)) :=
  (f.chord_seam hM hr w).mono hM (fun _ h =>
    Eq.symm (frontier_lt_subset_eq continuous_const
      (stereo_continuous.sub continuous_const).norm h)) isClosed_frontier

theorem score_rim (a b : ℝ) : Seam (planeNet G.net) (frontier {z | b < f.score a (stereo z)}) := by
  have hp : f.pole a ≠ 0 := by
    intro h
    have he := f.pole_dot a a
    rw [h,inner_zero_right] at he
    linarith only [he,mul_self_nonneg a]
  refine (spherical hM hr hp (a-b)).mono hM ?_ isClosed_frontier
  have hc : Continuous (fun z => f.score a (stereo z)) :=
    continuous_const.sub (continuous_const.inner stereo_continuous)
  intro z hz
  have he : b = a - ⟪f.pole a,stereo z⟫ := frontier_lt_subset_eq continuous_const hc hz
  change ⟪f.pole a,stereo z⟫ = a-b
  linarith only [he]

theorem cut_rim (p : ℝ × ℝ) (b : ℝ) : Seam (planeNet G.net) (frontier (f.cut p b)) := by
  have hs := spherical hM hr (norm_ne_zero_iff.mp (f.norm_tangent.trans_ne one_ne_zero)) 0
  have hc : Continuous (fun z => ⟪f.tangent,stereo z⟫) := continuous_const.inner stereo_continuous
  have hl := hs.mono hM (frontier_lt_subset_eq hc continuous_const) isClosed_frontier
  have hu : Seam (planeNet G.net) (frontier {z | 0 < ⟪f.tangent,stereo z⟫}) :=
    hs.mono hM (fun _ h => Eq.symm (frontier_lt_subset_eq continuous_const hc h)) isClosed_frontier
  have ha := f.score_rim hM hr p.1 b
  have hb := f.score_rim hM hr p.2 b
  exact rim_union hM (rim_inter hM ha hb)
    (rim_union hM (rim_inter hM hl ha) (rim_inter hM hu hb))

theorem lower_rim (p : ℝ × ℝ) (w b : ℝ) : Seam (planeNet G.net) (frontier (f.lower p w b)) :=
  rim_inter hM (rim_inter hM (f.disk_rim hM hr _) (f.cut_rim hM hr _ _))
    (rim_union hM (f.outside_rim hM hr _) (f.cut_rim hM hr _ _))

theorem upper_rim (p : ℝ × ℝ) (w b : ℝ) : Seam (planeNet G.net) (frontier (f.upper p w b)) :=
  rim_inter hM (f.disk_rim hM hr _) (rim_union hM (f.cut_rim hM hr _ _)
    (rim_inter hM (f.disk_rim hM hr _) (f.cut_rim hM hr _ _)))

end Frame
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc
end
