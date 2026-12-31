module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Local.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Split.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Common geometric estimates for all four profiles on the
radius-two disk. On the comparison balls the prescribed floor is
a fixed multiple of the large source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Collar

open Critical Critical.Interaction Real Set
open QFTInfra.Foundation (Point)
open Radial (u z w)
open Inversion (denominator denominator_pos)
open scoped ContDiff

variable {d Δ κ s c T m l : ℝ} {x y : Point 2} {f : ℝ → ℝ}

def upper (d κ T : ℝ) := (2+(1-κ)^(-d))*T

def lower (d l : ℝ) := l*4^(-d)*2^(-d)

def gap (s : ℝ) := s / 16

theorem upper_two (d : ℝ) (hk : κ < 1) (hT : 0 ≤ T) : 2*T ≤ upper d κ T :=
  mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (rpow_pos_of_pos (sub_pos.mpr hk) _).le) hT

theorem lower_pos (d : ℝ) (hl : 0 < l) : 0 < lower d l := by unfold lower; positivity

theorem gap_pos (hs : 0 < s) : 0 < gap s := by unfold gap; positivity

theorem bound (h : Bound d κ (f ∘ axis)) (hk : κ < 1) (hT : 0 ≤ T) :
    Upper d (upper d κ T) (radial d T f) := by
  have hh := h.upper hT le_rfl hk
  exact ⟨hh.smooth,hh.nonneg,fun y => (hh.le y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_two) hT) (Sphere.weight_pos _ _).le)⟩

theorem constant_upper (d : ℝ) (hk : κ < 1) (hT : 0 ≤ T) :
    Upper d (upper d κ T) (fun x => T*Sphere.weight d x) := by
  have hh := Upper.spherical d hT
  have he : T ≤ upper d κ T := (by linarith only [hT] : T ≤ 2*T).trans (upper_two d hk hT)
  exact ⟨hh.smooth,hh.nonneg,fun y => mul_le_mul_of_nonneg_right he (Sphere.weight_pos _ _).le⟩

theorem lipschitz (x y : Point 2) : |axis y-axis x| ≤ radius (y-x) := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := (univ : Set ℝ))
    (fun r _ => (Radial.z_deriv r).hasDerivWithinAt) (C := 1) (fun r _ => ?_)
    convex_univ (mem_univ (radius x)) (mem_univ (radius y))
  · rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul,Radial.z_axis,Radial.z_axis] at h
    exact h.trans (Screen.radius_diff _ _)
  rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (Radial.w_pos _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Radial.w_le _)).trans (Radial.u_abs _)

theorem near_floor (h : Bound d κ (f ∘ axis)) (hd : 0 ≤ d) (hm : 0 < m)
    (hl : 0 < l) (hT : l*m^d ≤ T) (hs : s ≤ 1) (hx : radius x ≤ 2)
    (y : Point 2) (hy : radius (y-x) ≤ gap s) :
    lower d l*m^d ≤ radial d T f y := by
  have hh : radius y ≤ 3 := by
    unfold gap at hy
    linarith only [Screen.radius_triangle x y,hy,hx,hs]
  have hp : 0 ≤ radius y := sqrt_nonneg _
  have hw : 4^(-d) ≤ Sphere.weight d y :=
    rpow_le_rpow_of_nonpos (denominator_pos y)
      (by nlinarith only [hh,hp]) (neg_nonpos.mpr hd)
  have ha : 0 ≤ l*m^d := by positivity
  have hb : l*m^d*4^(-d) ≤ T*Sphere.weight d y :=
    mul_le_mul hT hw (by positivity) (ha.trans hT)
  exact (le_of_eq (by unfold lower; ring : lower d l*m^d = l*m^d*4^(-d)*2^(-d))).trans
    (mul_le_mul hb (h.range y).1 (by positivity) ((by positivity : 0 ≤ l*m^d*4^(-d)).trans hb))

theorem axis_nonneg (hx : radius x ≤ 2) : 0 ≤ axis x := by
  have hp : 0 ≤ radius x := sqrt_nonneg _
  exact div_nonneg (by nlinarith only [hx,hp] : 0 ≤ 1-radius x^2/4) (denominator_pos _).le

theorem near_cap (hs : 0 < s) (hx : radius x ≤ 2)
    (y : Point 2) (hy : radius (y-x) ≤ 2*gap s) (d T c : ℝ) :
    radial d T (bridge d c s) y = radial d T (cap d c) y := by
  have hh : -s ≤ axis y := by
    unfold gap at hy
    linarith only [(abs_le.mp ((lipschitz _ _).trans hy)).1,axis_nonneg hx,hs]
  rw [radial,radial,source,source,Function.comp_apply,Function.comp_apply,bridge_cap hs hh]

theorem far_constant (hs : 0 < s) (hx : 3*s ≤ axis x)
    (y : Point 2) (hy : radius (y-x) ≤ 2*gap s) (d T c : ℝ) :
    radial d T (reverse (bridge d c s)) y = T * Sphere.weight d y := by
  have hh : -axis y ≤ -2*s := by
    unfold gap at hy
    linarith only [(abs_le.mp ((lipschitz _ _).trans hy)).1,hx,hs]
  rw [radial,source,Function.comp_apply,reverse,bridge_far hs hh,mul_one]

theorem near_axis (hs : 0 < s) (hx : |axis x| ≤ 3*s)
    (hy : radius (y-x) ≤ 2*(2*gap s)) : |-axis y| ≤ 2*(2*s) := by
  unfold gap at hy
  rw [abs_neg]
  have h := abs_le.mp ((lipschitz _ _).trans hy)
  exact abs_le.mpr ⟨by linarith only [h.1,(abs_le.mp hx).1,hs],
    by linarith only [h.2,(abs_le.mp hx).2,hs]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Collar
end
