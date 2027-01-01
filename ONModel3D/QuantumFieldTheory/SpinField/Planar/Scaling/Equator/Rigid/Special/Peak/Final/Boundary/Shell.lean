module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Boundary.Velocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrate a moving boundary term on the outer shell.
The radial velocity may grow quadratically, and the decay
of the gain still supplies the required quarter power. -/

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

def shellCost (B E H : ℝ) :=
  B*H*Optics.amplitude B E*(2:ℝ)^(17/4:ℝ)*5^3*volume.real (closedBall (0:Point 2) 1)

def edge (F : Frame) (w : Window) (L : Point 2 → ℝ) (d : Point 2) (V : Point 2 → Point 2)
    (y : Point 2) :=
  fderiv ℝ (cut w.f) (y+d) (V y) * gain F.ν F.t (exp (L y))

theorem cut_derivative (hb : Optics.Constants F.ν B) (hw : 0 < w.f) (y : Point 2) :
    ‖fderiv ℝ (cut w.f) y‖ ≤ B/w.f :=
  norm_fderiv_le_of_lip' ℝ (div_nonneg (zero_le_one.trans hb.price.1) hw.le)
    (.of_forall fun z => (Real.norm_eq_abs _).le.trans (hb.edges _ hw z y))

theorem shell_gain (hb : Optics.Constants F.ν B) (hw : Shell w E)
    (hs : ∀ y, (1+‖y‖)^2 ≤ Optics.cost E * exp (L y)) (hy : w.f/2 ≤ ‖y‖) :
    gain F.ν F.t (exp (L y)) ≤
      Optics.amplitude B E*((2:ℝ)^(17/4:ℝ) * w.f^(-(17/4:ℝ))) := by
  have hp := hw.pos
  have he : w.f/2 ≤ 1+‖y‖ := by linarith only [hy]
  have hi := zero_lt_one.trans_le (Optics.cost_one hw.one)
  refine (hb.price.gain_le (Optics.cost_one hw.one) (hs y) F.t).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (rpow_le_rpow_of_nonpos (half_pos hp) he (by norm_num : -(17/4:ℝ) ≤ 0)).trans_eq ?_
  rw [Real.div_rpow hp.le two_pos.le,Real.rpow_neg two_pos.le,div_inv_eq_mul,mul_comm]

theorem shell_bound (hb : Optics.Constants F.ν B) (hw : Shell w E) (hd : ‖d‖ ≤ E)
    (hs : ∀ y, (1+‖y‖)^2 ≤ Optics.cost E * exp (L y))
    (hH : 0 ≤ H) (hv : ∀ y, ‖y‖ ≤ 5*w.f → ‖V y‖ ≤ H*w.f^2) (y : Point 2) :
    |edge F w L d V y| ≤ (B*H*w.f)*
      (Optics.amplitude B E*((2:ℝ)^(17/4:ℝ)*w.f^(-(17/4:ℝ)))) := by
  have hp := hw.pos
  have he := zero_lt_one.trans_le hb.price.1
  have ha := zero_lt_one.trans_le (Optics.amplitude_ge hb.price.1 hw.one)
  unfold edge
  rw [abs_mul,abs_of_pos (Equator.Quiet.Profile.gain_pos (exp_pos _))]
  by_cases hy : fderiv ℝ (cut w.f) (y+d) (V y) = 0
  · rw [hy,abs_zero,zero_mul]
    positivity
  obtain ⟨hlo,hhi⟩ := hw.support hd hy
  refine mul_le_mul ?_ (shell_gain hb hw hs hlo) (Equator.Quiet.Profile.gain_pos (exp_pos _)).le
    (by positivity)
  rw [← Real.norm_eq_abs]
  exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
    (cut_derivative hb hp _) (hv y hhi) (norm_nonneg _) (by positivity))).trans_eq
    (by field_simp)

end Boundary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
