module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Sine.Neutral

/-! The term without direct lines is exactly the same-sign double
coefficient. Subtracting it shows that the second moment on a single
physical field path is bounded by twice the sine correlation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail

open NonGaussian Threshold StatisticalMechanics
open Susceptibility.Average PhaseDiagram
open PhaseDiagram.XY (evaluation)
open PhaseDiagram.XY.Current (monomial_mul monomial_single)
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large.Response (tilt continuous_tilt)
open FixedCenter.Large.Plane (re_points im_points)
open Rotor (X Y continuous_X continuous_Y)

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)

theorem disjoint_eq (x y : V) :
    disjoint R x y = R.read (evaluation x ^ 2 * evaluation y ^ 2) := by
  have he (z : V) : token none (some z) = 0 := Pi.single_eq_of_ne (by simp) _
  rw [disjoint,div_eq_iff (R.Z_pos 1).ne',endAt_two,tag_comm R (token none + token none),
    endAt_tag _ _ _ (fun z => by simp only [Pi.add_apply,he,add_zero]),
    endAt_tag _ _ _ (fun z => by simp only [Pi.add_apply,he,add_zero]),
    tag_full,Bridge.Sector.residual_one,mul_comm (R.read _)]
  simp only [token,monomial_mul,monomial_single,pow_one]
  refine congrArg (R.Z 1 * ·) (Ghost.read R _ _ fun z => ?_)
  change (z (some y) * z (some y) * z (some x) * z (some x)) /
      (z none * z none * z none * z none) = (z (some x)/z none)^2 * (z (some y)/z none)^2
  rw [div_pow,div_pow,div_mul_div_comm]
  simp only [sq]
  ac_rfl

variable {h : ℝ} {L : Side}

theorem periodic_split (hh : 0 ≤ h) (z : Cube L) :
    neutral (rotor L hh) z 0 = disjoint (rotor L hh) z 0 + 2 * periodicSine L h z := by
  let p : XY.Charge (Cube L) := XY.evaluation z ^ 2 * XY.evaluation 0 ^ 2
  let F (σ : Cube L → Spin 2) := XY.re (p (XY.points (Cube L) σ))
  let G (σ : Cube L → Spin 2) := (X 0 σ * X z σ) * (Y 0 σ * Y z σ)
  have hd (i : Cube L) : Continuous fun σ : Cube L → Spin 2 => XY.points (Cube L) σ i :=
    XY.point.continuous.comp (continuous_apply i)
  have hf : Continuous F := XY.continuous_re.comp (((hd z).pow 2).mul ((hd 0).pow 2))
  have hg : Continuous G :=
    ((continuous_X 0).mul (continuous_X z)).mul ((continuous_Y 0).mul (continuous_Y z))
  have hi (a : Circle) : XY.im (a * a) = 2 * (XY.re a * XY.im a) := by
    change (a.val * a.val).im = 2 * (a.val.re * a.val.im)
    rw [Complex.mul_im]
    ring
  have he : (fun σ : Cube L → Spin 2 =>
      XY.re ((XY.evaluation z ^ 2 / XY.evaluation 0 ^ 2 :
        XY.Charge (Cube L)) (XY.points (Cube L) σ))) = fun σ => F σ + 8 * G σ := by
    funext σ
    change XY.re (XY.points (Cube L) σ z ^ 2 / XY.points (Cube L) σ 0 ^ 2) =
      XY.re (XY.points (Cube L) σ z ^ 2 * XY.points (Cube L) σ 0 ^ 2) + 8 * G σ
    rw [sq,sq,XY.real_div,XY.real_mul (_ * _) (_ * _),hi,hi,re_points,im_points,re_points,im_points]
    unfold G X Y
    ring
  rw [neutral,disjoint_eq,Rotor.read_spin,Rotor.read_spin,rotor_spin,he,
    LayerBridge.Capacity.mean_add _ hf (hg.const_mul 8) (continuous_tilt ..),
    LayerBridge.Capacity.mean_const_mul,periodicSine,← mul_assoc]
  norm_num
  rfl

theorem time_two_sine (hh : 0 ≤ h) (z : Cube L) :
    expectation (rotor L hh) (time z * time 0) ≤ 2 * periodicSine L h z := by
  have he := periodic_split hh z
  rw [neutral_split] at he
  have hd : 0 ≤ direct (rotor L hh) z 0 := div_nonneg
    (mul_nonneg zero_le_two (line_nonneg _ (line_nonneg _ (partition_nonneg _) z 0) z 0 full))
    ((rotor L hh).Z_pos 1).le
  linarith only [he,hd]


open FixedCenter.Large.Response (gap mean_shift)

theorem periodic_moment (hh : 0 ≤ h) (z : Cube L) :
    (rotor L hh).moment z 2 = gap (N := 2) betaChi (project L) 0 1 h := by
  rw [Rotor.moment,sq]
  change (rotor L hh).mixed z z = _
  rw [Rotor.mixed_charge,rotor_spin,← second_mean]
  have ht := mean_shift betaChi (project L) 0 h (continuous_second (0 : Cube L)) z
  simpa only [Field.second,Susceptibility.Probe.charge_pair,torusShift,add_zero] using ht

theorem periodic_upper (hh : 0 ≤ h) (z : Cube L) :
    neutral (rotor L hh) z 0 ≤
      (gap (N := 2) betaChi (project L) 0 1 h)^2 + 2 * periodicSine L h z := by
  have ht := disjoint_upper (rotor L hh) z 0
  rw [periodic_moment,periodic_moment,← sq] at ht
  rw [periodic_split]
  exact add_le_add ht le_rfl

theorem periodic_neutral (hh : 0 ≤ h) (x y : Cube L) :
    neutral (rotor L hh) x y = neutral (rotor L hh) (x-y) 0 := by
  let F (σ : Cube L → Spin 2) :=
    XY.re (XY.points (Cube L) σ (x-y) ^ 2 / XY.points (Cube L) σ 0 ^ 2)
  have hd (i : Cube L) : Continuous fun σ : Cube L → Spin 2 => XY.points (Cube L) σ i :=
    XY.point.continuous.comp (continuous_apply i)
  have hf : Continuous F := XY.continuous_re.comp (((hd _).pow 2).div' ((hd 0).pow 2))
  have ht := mean_shift betaChi (project L) 0 h hf y
  rw [neutral,neutral,Rotor.read_spin,Rotor.read_spin,rotor_spin]
  change LeeYang.mean (tilt betaChi (project L) 0 h)
    (fun σ => XY.re (XY.point (σ x) ^ 2 / XY.point (σ y) ^ 2)) = _
  refine Eq.trans ?_ ht
  refine congrArg _ (funext fun σ => ?_)
  change _ = XY.re (XY.point (σ (y+(x-y))) ^ 2 / XY.point (σ (y+0)) ^ 2)
  rw [add_sub_cancel,add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail
