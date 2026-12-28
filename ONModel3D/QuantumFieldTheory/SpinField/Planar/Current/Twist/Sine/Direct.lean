module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary.Green

/-! Both physical lines in a direct pairing retain the physical field.
Bounding one of the two by the full ordinary correlation leaves the
exact transverse kernel for the other. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine

open StatisticalMechanics Susceptibility.Average NonGaussian
open PhaseDiagram.XY (evaluation)
open PhaseDiagram.XY.Current (monomial_mul monomial_single)
open Current.Field Trail

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)

theorem two_ends (x y : V) :
    endAt R x (endAt R y (Trail.partition R)) full = R.Z 1 * R.mixed x y := by
  rw [endAt_one,tag_comm R (token none),endAt_tag R _ (token none) (fun _ =>
      Pi.single_eq_of_ne (by simp) _),tag_full,Bridge.Sector.residual_one]
  simp only [token,monomial_mul,monomial_single,pow_one]
  refine congrArg (R.Z 1 * ·) (Ghost.read R _ _ fun z => ?_)
  change z (some y) * z (some x) / (z none * z none) =
    z (some x) / z none * (z (some y) / z none)
  rw [div_mul_div_comm,mul_comm (z (some y))]

theorem line_eq (x y : V) :
    line R.base x y (Trail.partition R) full = R.Z 1 * (2 * Imaginary.K R x y) := by
  have h := congrArg (fun F : Weight V => F full) (Trail.pair R x y)
  simp only [tag_full,token,Bridge.Sector.residual_single,Ghost.ordinary,
    ContinuousMap.add_apply,two_ends] at h
  rw [← Imaginary.real_kernel,mul_sub, h,add_sub_cancel_right]

theorem line_le (x y : V) :
    line R.base x y (Trail.partition R) ≤
      R.read (evaluation x / evaluation y) • Trail.partition R := by
  rw [← Ghost.ordinary R x y,← Bridge.Sector.residual_single]
  refine le_trans ?_ (tag_le R _ _)
  change line R.base x y (Trail.partition R) ≤ tag R (token (some x)) (token (some y))
  rw [Trail.pair]
  exact le_add_of_nonneg_right (endAt_nonneg R x (endAt_nonneg R y (partition_nonneg R)))

theorem mixed_le (x y : V) : R.mixed x y ≤ R.moment x 1 * R.moment y 1 := by
  have h := endAt_mono R x (one_le R y)
  rw [map_smul] at h
  have hh := h full
  change endAt R x (endAt R y (Trail.partition R)) full ≤
    (R.moment y 1 • endAt R x (Trail.partition R)) full at hh
  rw [two_ends,ContinuousMap.smul_apply,smul_eq_mul,one_full] at hh
  exact le_of_mul_le_mul_left (hh.trans_eq (by ring)) (R.Z_pos _)

theorem direct_le (x y : V) :
    direct R x y ≤ 4 * (2 * Imaginary.K R x y + R.moment x 1 * R.moment y 1) *
      Imaginary.K R x y := by
  have h := line_mono R x y (line_le R x y)
  rw [map_smul] at h
  have ht := h full
  change line R.base x y (line R.base x y (Trail.partition R)) full ≤
    (R.read _ • line R.base x y (Trail.partition R)) full at ht
  rw [ContinuousMap.smul_apply,smul_eq_mul,line_eq] at ht
  have hk : 0 ≤ Imaginary.K R x y :=
    Stiffness.Slab.kernel_nonneg (by decide) R.ferro x y
  have hp := R.Z_pos 1
  have he : R.read (evaluation x / evaluation y) ≤
      2 * Imaginary.K R x y + R.moment x 1 * R.moment y 1 := by
    linarith only [Imaginary.real_kernel R x y,mixed_le R x y]
  rw [direct,div_le_iff₀ hp]
  refine (mul_le_mul_of_nonneg_left ht zero_le_two).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ R.Z 1 * (2 * Imaginary.K R x y))) zero_le_two).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine
