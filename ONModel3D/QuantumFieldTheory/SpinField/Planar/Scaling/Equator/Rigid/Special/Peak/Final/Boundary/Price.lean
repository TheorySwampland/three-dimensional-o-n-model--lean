module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Boundary.Shell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The one shell estimate controls both cutoff errors.
The power retained after integration is independent of the
coefficient of the displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open Source (quadratic quadratic_nonneg)
open QFTInfra.Foundation (Point radius)
open UniqueCFT (specialDenom specialMap sqLength sqLength_smul)
open scoped Topology

namespace Boundary

variable {t s r u v h : ℝ} {q z x y : Point 2}

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Equator.Quiet.Profile (gain codim)
open Source.Insertion (driveTest Curve point_bounded)

variable {F : Frame} {w : Window}

variable {E B J K D₀ E₀ M n : ℝ} {L a : Point 2 → ℝ} {p : Band.Chart}

open Metric

variable {d : Point 2} {V : Point 2 → Point 2} {H : ℝ}

theorem shell_estimate (hb : Optics.Constants F.ν B) (hw : Shell w E) (hd : ‖d‖ ≤ E)
    (hs : ∀ y, (1+‖y‖)^2 ≤ Optics.cost E * exp (L y))
    (hH : 0 ≤ H) (hv : ∀ y, ‖y‖ ≤ 5*w.f → ‖V y‖ ≤ H*w.f^2) :
    (∫ y, |edge F w L d V y|) ≤ shellCost B E H * w.f^(-(1/4:ℝ)) := by
  have hp := hw.pos
  let f (y : Point 2) := |edge F w L d V y|
  have he : (∫ y, f y) = ∫ y in closedBall (0:Point 2) (5*w.f), f y := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    have hi : fderiv ℝ (cut w.f) (y+d) (V y) = 0 :=
      by_contra fun ho => hy (mem_closedBall.mpr (by rw [dist_zero_right]; exact (hw.support hd ho).2))
    simp only [f,edge,hi,zero_mul,abs_zero]
  have hh := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := closedBall (0:Point 2) (5*w.f)) (f := f) measure_closedBall_lt_top fun y _ =>
      (Real.norm_of_nonneg (abs_nonneg _)).le.trans (shell_bound hb hw hd hs hH hv y)
  change (∫ y, f y) ≤ _
  rw [he]
  refine ((le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans hh)).trans_eq ?_
  have hk : w.f ^ (-(1/4:ℝ)) = w.f^4 * w.f^(-(17/4:ℝ)) := by
    rw [← rpow_natCast,← rpow_add hp]
    norm_num
  rw [Measure.addHaar_real_closedBall' volume 0 (by positivity : 0 ≤ 5*w.f),
    show Module.finrank ℝ (Point 2) = 3 by simp [Point],hk,shellCost]
  ring

theorem nonnegative (hb : 1 ≤ B) (he : 1 ≤ E) (hh : 0 ≤ H) : 0 ≤ shellCost B E H := by
  have hp := zero_le_one.trans hb
  have hi := zero_le_one.trans (Optics.amplitude_ge hb he)
  unfold shellCost
  positivity

end Boundary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
