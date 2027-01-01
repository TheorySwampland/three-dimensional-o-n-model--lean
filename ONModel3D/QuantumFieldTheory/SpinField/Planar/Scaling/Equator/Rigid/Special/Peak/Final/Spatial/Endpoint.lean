module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Spatial.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Evaluate the initial and final conformal charts and
their unsmoothed contributions to the exchange. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion
open Source.Lattice (Window direction outer)
open Source (quadratic quadratic_nonneg)
open QFTInfra.Foundation (Point radius)
open UniqueCFT (specialDenom specialMap sqLength sqLength_smul)
open scoped Topology

namespace Spatial

variable {t s r u v h : ℝ} {q z x y : Point 2}

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Equator.Quiet.Profile (gain codim)
open Source.Insertion (driveTest Curve point_bounded)

variable {F : Frame} {w : Window}

theorem length_eq (t : ℝ) (hs : 0 < s) (x : Point 2) (u : ℝ) :
    lengthLog t s x u = Single.length (time t s x u) s (center t s x u) := by
  funext y
  have hp := mul_pos (exp_pos t) (U_pos hs.le x u)
  rw [Single.length,time,center,exp_neg,exp_add,exp_log (U_pos hs.le x u),smul_add,
    inv_smul_smul₀ hp.ne',lengthLog]

theorem length_last (t : ℝ) (hs : 0 < s) (x : Point 2) :
    lengthLog t s x 1 = Single.length t s (exp t • x) := by
  funext y
  rw [lengthLog_last t hs.le,Single.length,exp_neg,smul_add,inv_smul_smul₀ (exp_pos t).ne']

theorem center_last (t : ℝ) (hs : 0 < s) (x : Point 2) :
    center t s x 1 = exp t • x := by
  rw [center,U,one_pow,one_mul,← D,div_self (D_pos hs.le x).ne',mul_one,one_smul]

theorem start (F : Frame) (w : Window) (n t : ℝ) (hs : 0 < s) :
    diagonal F w n t s 0 =
      ∫ x, Source.Cap.window n (atPoint s x) * Seam.k F w (shiftTime t s x) s x := by
  unfold diagonal
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hl : lengthLog t s x 0 = Single.length (shiftTime t s x) s 0 := by
    funext y
    rw [lengthLog_zero t hs.le,initialLog,Single.length,add_zero,exp_neg]
  simp only [density,response,hl,center,zero_smul,smul_zero,moving,Source.Motion.J,zero_mul,
    add_zero,div_one,Seam.k,Real.exp_ofNat_mul,exp_shiftTime t hs.le,mul_pow]
  ring

def left (F : Frame) (w : Window) (t s : ℝ) (x : Point 2) :=
  exp (6*t) * Single.kernel F w.u (Single.window w (exp t • x))
    (Single.length t s (exp t • x)) (-(exp t) • x)

theorem finish (F : Frame) (w : Window) (n t : ℝ) (hs : 0 < s) :
    diagonal F w n t s 1 =
      ∫ x, Source.Cap.window n (atPoint s x) * left F w t s x := by
  unfold diagonal
  refine integral_congr_ae (.of_forall fun x => ?_)
  have he : J s x 1 = 1 := by rw [Source.Motion.J,one_mul,← D,div_self (D_pos hs.le x).ne']
  simp only [density,response,center_last t hs,length_last t hs,moving,he,one_pow,mul_one,
    left,mul_assoc]

end Spatial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
