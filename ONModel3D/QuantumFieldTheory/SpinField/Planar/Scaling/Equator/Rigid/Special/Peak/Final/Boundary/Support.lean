module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Boundary.Effect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Both cutoff derivatives live on a common shell. It
does not meet the original hole or the moving sensor. -/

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

open Equator.Quiet.Profile.Insertion (cut_one cut_zero)
open Metric

structure Shell (w : Window) (E : ℝ) : Prop where
  one : 1 ≤ E
  hole : 0 < w.u
  small : w.u ≤ 1
  wide : 16*E ≤ w.f

namespace Shell

variable {d V : Point 2} (hw : Shell w E)
include hw

theorem pos : 0 < w.f :=
  lt_of_lt_of_le (mul_pos (by norm_num) (zero_lt_one.trans_le hw.one)) hw.wide

theorem room : E ≤ w.f := by linarith only [hw.wide,hw.one]

theorem support (hd : ‖d‖ ≤ E) (hv : fderiv ℝ (cut w.f) (y+d) V ≠ 0) :
    w.f/2 ≤ ‖y‖ ∧ ‖y‖ ≤ 5*w.f := by
  have hh (k : ℝ) (h : cut w.f =ᶠ[𝓝 (y+d)] fun _ => k) : False := by
    apply hv
    rw [h.fderiv_eq,fderiv_const_apply]; rfl
  constructor
  · by_contra! he
    have hl : ‖y+d‖ < w.f := by linarith only [norm_add_le y d,he,hd,hw.wide,hw.one]
    exact hh 1 ((continuous_norm.continuousAt.eventually_lt_const hl).mono fun _ h =>
      cut_one hw.pos h.le)
  by_contra! he
  have hp := norm_sub_le (y+d) d
  rw [add_sub_cancel_right] at hp
  have hl : 4*w.f < ‖y+d‖ := by linarith only [he,hd,hp,hw.wide,hw.one]
  exact hh 0 ((continuous_norm.continuousAt.eventually_const_lt hl).mono fun _ h =>
    cut_zero hw.pos h.le)

theorem outside (hp : w.f/2 ≤ ‖y‖) :
    cut w.u y = 0 ∧ 1 ≤ ‖y‖ ∧ 2*E < ‖y‖ :=
  ⟨cut_zero hw.hole (by linarith only [hw.small,hw.wide,hw.one,hp]),
    by linarith only [hw.wide,hw.one,hp],by linarith only [hw.wide,hw.one,hp]⟩

end Shell

end Boundary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
