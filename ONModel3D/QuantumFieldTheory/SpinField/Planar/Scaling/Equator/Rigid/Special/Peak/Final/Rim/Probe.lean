module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Boundary.Data
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Dilation.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same derivative bound controls a central
sensor as controls the translated optical tests. Its total
mass carries the volume scaling of the central reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Rim

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Source.Lattice (siteAt)
variable {f g : Point 2 → ℝ} {x y : Point 2} {B C D K : ℝ} {n : ℕ}

open Equator.Quiet.Profile.Insertion (kernel kernel_zero)
variable {E h M D₀ E₀ : ℝ} {c : Point 2}

theorem probe (hh : 0 < h) (t : ℝ) (c y : Point 2) :
    Pole.sensor h t c y = h⁻¹^3 * localKernel 0 (h⁻¹ • (exp (-t) • (y+c))) := by
  have hz : ‖(0:Point 2)‖ ≤ 1/100 := by simp
  have hd (x : Point 2) : denominator 0 x 1 = 1 := by simp [denominator,quadratic_dot]
  have hp (x : Point 2) : path 0 x 1 = x := by simp [path,hd]
  have hm (x : Point 2) : localKernel 0 x = kernel 1 x := by
    rw [localKernel_eq hz (show 0 < denominator 0 x 1 by rw [hd]; exact one_pos),hp]
  rw [hm]
  simpa only [Pole.sensor,smul_inv_smul₀ hh.ne'] using
    kernel_scale hh (h⁻¹ • (exp (-t) • (y+c)))

theorem price (hh : h ∈ Ioc (0:ℝ) 1) (ht : 0 ≤ t) (c : Point 2)
    (he : 1 ≤ E) (hk : 1 ≤ K) (hc : Boundary.Controlled K) :
    Single.Test (Boundary.cost K E h) (Pole.sensor h t c) := by
  have hp := zero_le_one.trans hk
  have hv := hh.1
  have hu := (one_le_inv₀ hv).mpr hh.2
  have hd := hc 0 (by simp)
  refine ⟨Phase.sensor h t c,fun y => ?_,fun x y => ?_⟩
  · rw [probe hv,abs_mul,abs_of_pos (by positivity : 0 < h⁻¹^3),mul_comm]
    exact mul_le_mul ((hd.2.1 _).trans (le_mul_of_one_le_right hp he))
      (pow_le_pow_right₀ hu (by decide)) (by positivity) (by positivity)
  rw [probe hv,probe hv,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < h⁻¹^3)]
  refine (mul_le_mul_of_nonneg_left (hd.2.2 _ _) (by positivity : 0 ≤ h⁻¹^3)).trans ?_
  rw [← smul_sub,← smul_sub,add_sub_add_right_eq_sub,norm_smul,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hv).le,Real.norm_of_nonneg (exp_pos _).le]
  have hh := (exp_le_one_iff.mpr (neg_nonpos.mpr ht)).trans he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ K*h⁻¹^4*‖x-y‖) |>.trans_eq ?_)
  · exact le_of_eq (by ring)
  · unfold Boundary.cost
    ring

theorem mass (hh : 0 < h) (t : ℝ) (c : Point 2) :
    (∫ y, Pole.sensor h t c y) = exp (3*t) := by
  rw [show Pole.sensor h t c = fun y => (fun z => kernel h (exp (-t) • z)) (y+c) from rfl,
    integral_add_right_eq_self,Measure.integral_comp_smul_of_nonneg (volume : Measure (Point 2)) (kernel h) (exp (-t)) (hR := (exp_pos _).le),
    show Module.finrank ℝ (Point 2) = 3 by simp [Point],smul_eq_mul,kernel_unit hh,mul_one,
    exp_neg,inv_pow,inv_inv]
  rw [exp_ofNat_mul]

theorem near (hh : 0 < h) (hs : Pole.sensor h t c y ≠ 0) :
    ‖y+c‖ ≤ exp t*h := by
  have he := (lt_of_not_ge fun ha => hs (kernel_zero hh ha)).le
  rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at he
  exact he

end Rim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
