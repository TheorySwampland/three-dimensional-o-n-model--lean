module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Phase.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Length.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Ward.Direction
import Mathlib.Tactic.Ring

/-! The optical length and the probability test follow the
same spatial characteristic. Only the length has an additive
term in the dilation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Dilation

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Equator.Quiet.Profile.Insertion (kernel kernel_smooth)
open Equator.Quiet.Profile (gain)
open Equator.Quiet.Profile.Transport.Ward (dilation dilation_value dilation_weight
  scalar variation variation_eq)
variable {L G : Point 2 → ℝ} {c y : Point 2} {h r : ℝ}

def speed (c : Point 2) (L : Point 2 → ℝ) (y : Point 2) :=
  -fderiv ℝ L y (c+y)

def slope (c : Point 2) (L : Point 2 → ℝ) (y : Point 2) := 1 + speed c L y

def path (c y : Point 2) (v : ℝ) := exp (-v) • (y+c) - c

theorem zero (c y : Point 2) : path c y 0 = y := by simp [path]

theorem velocity (c y : Point 2) : HasDerivAt (path c y) (-(c+y)) 0 := by
  unfold path
  simpa only [Pi.neg_apply,neg_zero,exp_zero,mul_neg,mul_one,neg_smul,one_smul,add_comm y c] using!
    (((hasDerivAt_id' (0:ℝ)).neg.exp.smul_const (y+c)).sub_const c)

theorem length_smooth (t : ℝ) (hs : 0 ≤ s) (c : Point 2) :
    ContDiff ℝ 1 (Single.length t s c) := by
  have hq : ContDiff ℝ 1 (fun y : Point 2 => Q s (exp (-t) • (y+c))) :=
    contDiff_const.mul (((Equator.Quiet.Sphere.smooth_radius.of_le
      (by simp)).div_const _).comp
      ((contDiff_const (c := exp (-t))).smul (contDiff_id.add contDiff_const)))
  exact contDiff_const.add ((contDiff_const.add hq).log (fun _ => (D_pos hs _).ne'))

theorem sensor_smooth (h t : ℝ) (c : Point 2) :
    ContDiff ℝ 1 (Pole.sensor h t c) :=
  ((kernel_smooth h).of_le (by simp)).comp ((contDiff_const (c := exp (-t))).smul
    (contDiff_id.add contDiff_const))

theorem carry (c y : Point 2) (t v : ℝ) :
    exp (-t) • (path c y v+c) = exp (-(t+v)) • (y+c) := by
  rw [path,sub_add_cancel,smul_smul,← exp_add,show -t + -v = -(t+v) by ring]

theorem length_deriv (t : ℝ) (hs : 0 ≤ s) (c y : Point 2) :
    HasDerivAt (fun r => Single.length r s c y) (slope c (Single.length t s c) y) t := by
  have hd := (length_smooth t hs c).differentiable (by simp) y
  have hh := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (velocity c y) (zero c y).symm
  have hl : HasDerivAt (fun v => Single.length (t+v) s c y)
      (slope c (Single.length t s c) y) 0 := by
    refine (((hasDerivAt_id' (0:ℝ)).add hh).congr_of_eventuallyEq ?_).congr_deriv ?_
    · refine .of_forall fun v => ?_
      simp only [Pi.add_apply,Single.length,Function.comp_def,carry]
      ring
    simp only [slope,speed,map_neg]
  simpa only [Function.comp_def,add_sub_cancel,mul_one,show ∀ r : ℝ, t+(r-t) = r by
    intro r; ring] using hl.comp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm

theorem sensor_deriv (h t : ℝ) (c y : Point 2) :
    HasDerivAt (fun r => Pole.sensor h r c y) (speed c (Pole.sensor h t c) y) t := by
  have hd := (sensor_smooth h t c).differentiable (by simp) y
  have hh := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (velocity c y) (zero c y).symm
  have hl : HasDerivAt (fun v => Pole.sensor h (t+v) c y)
      (speed c (Pole.sensor h t c) y) 0 := by
    refine (hh.congr_of_eventuallyEq ?_).congr_deriv ?_
    · refine .of_forall fun v => ?_
      simp only [Pole.sensor,Function.comp_def,carry]
    simp only [speed,map_neg]
  simpa only [Function.comp_def,mul_one,show ∀ r : ℝ, t+(r-t) = r by intro r; ring]
    using hl.comp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm

end Dilation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
