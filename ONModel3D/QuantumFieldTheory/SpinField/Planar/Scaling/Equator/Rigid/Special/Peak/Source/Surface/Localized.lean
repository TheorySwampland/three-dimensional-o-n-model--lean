module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Plane
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The annular logarithmic variation is smooth in both
its integration point and its observation point. At a fixed
smoothing scale its size is uniform over the whole chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Surface

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere (chord smooth_radius)
open scoped ContDiff Topology

variable {ρ : ℝ}

theorem chord_smooth (hρ : 0 < ρ) :
    ContDiff ℝ ∞ (Function.uncurry (chordLog ρ)) := by
  have hq : ContDiff ℝ ∞ (fun x : Point 2 => 1 + radius x ^ 2 / 4) :=
    contDiff_const.add (smooth_radius.div_const 4)
  have hc : ContDiff ℝ ∞ (Function.uncurry chord) :=
    (smooth_radius.comp (contDiff_fst.sub contDiff_snd)).div
      ((hq.comp contDiff_fst).mul (hq.comp contDiff_snd)) (fun _ => by positivity)
  refine (contDiff_const.sub (hc.div_const (4 * (1+ρ)))).log fun x => ?_
  apply ne_of_gt
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr
    (by change chord x.1 x.2 < _; linarith only [hρ,(chord_mem x.1 x.2).2]))

theorem local_smooth (n : ℝ) (hρ : 0 < ρ) :
    ContDiff ℝ ∞ (Function.uncurry (Cap.localized n ρ)) :=
  ((Cap.window_smooth n).comp contDiff_snd).mul
    (((chordLog_smooth hρ 0).comp contDiff_fst).add
      (((chordLog_smooth hρ 0).comp contDiff_snd).sub (chord_smooth hρ)))

theorem local_bound (n : ℝ) (hρ : 0 < ρ) :
    ∃ B : ℝ, ∀ z q, |Cap.localized n ρ z q| ≤ B := by
  let f (r : ℝ) := log (1 - r / (4 * (1 + ρ)))
  have hf : ContinuousOn f (Icc (0 : ℝ) 4) := by
    refine (continuousOn_const.sub (continuousOn_id.div_const _)).log fun r hr => ?_
    exact (sub_pos.mpr ((div_lt_one (by positivity)).mpr
      (by change r < _; linarith only [hρ, hr.2]))).ne'
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hm (p q : Point 2) : |chordLog ρ p q| ≤ B := by
    rw [← Real.norm_eq_abs]
    exact hB _ (chord_mem p q)
  refine ⟨B+(B+B),fun z q => ?_⟩
  rw [Cap.localized,abs_mul,abs_of_nonneg (Cap.window_range n q).1]
  refine (mul_le_of_le_one_left (abs_nonneg _) (Cap.window_range n q).2).trans ?_
  exact (abs_add_le ..).trans (add_le_add (hm 0 z)
    ((abs_sub ..).trans (add_le_add (hm 0 q) (hm z q))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Surface
end
