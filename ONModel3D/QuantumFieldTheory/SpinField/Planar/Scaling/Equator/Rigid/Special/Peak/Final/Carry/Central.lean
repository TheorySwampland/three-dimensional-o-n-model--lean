module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Carry.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Cross.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Definition
import Mathlib.Tactic.Ring

/-! The subtraction at the fixed center does not change
under the special motion or the sensor perturbation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open Source (quadratic quadratic_nonneg)
open QFTInfra.Foundation (Point radius)
open UniqueCFT (specialDenom specialMap sqLength sqLength_smul)
open scoped Topology

namespace Carry

variable {t s r u v h : ℝ} {q z x y : Point 2}

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Equator.Quiet.Profile (gain codim)
open Source.Insertion (driveTest Curve point_bounded)

variable {F : Frame} {w : Window}

def subtraction (F : Frame) (w : Window) (T : ℝ) :=
  ((F.count w.u - (3-codim F.ν (F.t+T))) *
    (cut w.f 0 * gain F.ν F.t (exp T))) • F.point 0

theorem subtraction_bounded (hρ : 0 < F.ρ) (w : Window) (T : ℝ) :
    IsBoundedObservable (subtraction F w T) :=
  (point_bounded hρ _).smul _

theorem subtraction_center (F : Frame) (w : Window) (L : Point 2 → ℝ) :
    Cross.center F w.u (subtraction F w (L 0)) (F.source (cut w.f) L) =
      F.insert w.u 0 (F.source (cut w.f) L) L := by
  have hc := Cross.centered F w.u (F.source (cut w.f) L) L
  rw [Frame.correction,Frame.position_zero] at hc
  exact hc

theorem direction_zero (t u : ℝ) (hh : 0 < h) (hp : h ≤ ‖atPoint s x‖) :
    Source.Lattice.direction t s h x u 0 = 0 := by
  rw [Source.Lattice.direction,pushed,smul_zero,path_origin,Source.Diagonal.probe,zero_sub]
  exact Equator.Quiet.Profile.Insertion.kernel_zero hh (by rwa [norm_neg])

theorem stationary (hs : 0 < s) (hh : 0 < h) (hp : h ≤ ‖atPoint s x‖) (t u r : ℝ) :
    along t s h x u r 0 = shiftTime t s x := by
  rw [Source.Lattice.along,Pi.add_apply,Pi.smul_apply,direction_zero t u hh hp,smul_zero,add_zero]
  exact exp_injective (exp_length_zero t hs x u)

theorem center_eq (F : Frame) (w : Window)
    (hs : 0 < s) (hh : 0 < h) (hp : h ≤ ‖atPoint s x‖) (t u r : ℝ) :
    let L := along t s h x u r
    Cross.center F w.u (subtraction F w (shiftTime t s x)) (F.source (cut w.f) L) =
      F.insert w.u 0 (F.source (cut w.f) L) L := by
  intro L
  rw [← stationary hs hh hp t u r]
  exact subtraction_center ..

end Carry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
