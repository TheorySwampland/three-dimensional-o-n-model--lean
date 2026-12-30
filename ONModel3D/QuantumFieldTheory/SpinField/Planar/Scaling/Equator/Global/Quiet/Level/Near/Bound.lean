module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Shape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform positive lower and upper bounds for both sides of the
bridge. All four densities belong to the class of physical sources. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near

open Real Set
open Critical.Interaction (radius)
open Inversion (denominator denominator_pos)
open QFTInfra.Foundation (Point)
open scoped ContDiff

structure Bound (d κ : ℝ) (f : Point 2 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  range : ∀ x, f x ∈ Icc ((2:ℝ)^(-d)) ((1-κ)^(-d))

variable {d κ c U T l Δ : ℝ} {f z : Point 2 → ℝ}

theorem cap_smooth (h : |c| < 1) (hz : ContDiff ℝ ∞ z) (hb : ∀ x, |z x| ≤ 1) (d : ℝ) :
    ContDiff ℝ ∞ (cap d c ∘ z) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have h₀ : 0 < 1 + c * z x :=
    (sub_pos.mpr h).trans_le (denominator_bounds le_rfl (hb x)).1
  exact (contDiff_const.add (contDiff_const.mul hz)).contDiffAt.rpow_const_of_ne h₀.ne'

theorem bridge_smooth (h : |c| < 1) (hz : ContDiff ℝ ∞ z) (hb : ∀ x, |z x| ≤ 1)
    (d s : ℝ) : ContDiff ℝ ∞ (bridge d c s ∘ z) :=
  contDiff_const.add (((cut_smooth s).comp hz).mul ((cap_smooth h hz hb d).sub contDiff_const))

theorem cap_bound (hd : 0 ≤ d) (hk : κ < 1) (hc : |c| ≤ κ) :
    Bound d κ (cap d c ∘ axis) :=
  ⟨cap_smooth (hc.trans_lt hk) axis_smooth axis_abs _,
    fun x => cap_bounds hd hk hc (axis_abs x)⟩

theorem bridge_bound (hd : 0 ≤ d) (hk : κ < 1) (hc : |c| ≤ κ) (s : ℝ) :
    Bound d κ (bridge d c s ∘ axis) :=
  ⟨bridge_smooth (hc.trans_lt hk) axis_smooth axis_abs _ _,
    fun x => bridge_bounds hd hk hc s (axis_abs x)⟩

theorem reverse_bound (hd : 0 ≤ d) (hk : κ < 1) (hc : |c| ≤ κ) (s : ℝ) :
    Bound d κ (reverse (bridge d c s) ∘ axis) :=
  ⟨bridge_smooth (hc.trans_lt hk) axis_smooth.neg (fun x => (abs_neg _).trans_le (axis_abs x)) _ _,
    fun x => bridge_bounds hd hk hc s ((abs_neg _).trans_le (axis_abs x))⟩

theorem rim_bound (hd : 0 ≤ d) (hk : κ < 1) (hc : |c| ≤ κ) (s : ℝ) :
    Bound d κ (rim d c s) :=
  ⟨contDiff_const.add ((band_smooth s).mul
    ((reverse_bound hd hk hc s).smooth.sub contDiff_const)),rim_bounds hd hk hc s⟩

theorem Bound.upper (h : Bound d κ f) (hu : 0 ≤ U) (ht : U ≤ T) (hk : κ < 1) :
    Upper d ((1-κ)^(-d)*T) (source d U f) := by
  have hs : ContDiff ℝ ∞ (source d U f) :=
    (contDiff_const.mul (Sphere.smooth_weight d)).mul h.smooth
  refine ⟨hs.contDiffOn,fun x => mul_nonneg (mul_nonneg hu (Sphere.weight_pos _ _).le)
    ((rpow_pos_of_pos zero_lt_two _).le.trans (h.range x).1),fun x => ?_⟩
  rw [source,mul_comm _ (f x),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (h.range x).2 ht hu
    (rpow_pos_of_pos (sub_pos.mpr hk) _).le) (Sphere.weight_pos _ _).le

def floor (d l : ℝ) := (2:ℝ)^(-d) * l / 5000

theorem floor_pos (d : ℝ) (hl : 0 < l) : 0 < floor d l := by unfold floor; positivity

theorem Bound.lower (h : Bound (3-Δ) κ f) (hΔ : Δ ∈ Ioo (0:ℝ) 1)
    (ht : 0 ≤ T) (hl : 0 < l) (hu : l*T ≤ U)
    {x : Point 2} (hx : radius x ^ 2 ≤ 64) :
    floor (3-Δ) l * T ≤ source (3-Δ) U f x := by
  have hw : 1/5000 ≤ Sphere.weight (3-Δ) x := (div_le_iff₀' (by norm_num : (0:ℝ) < 5000)).mpr
    (Strong.weight_floor hΔ hx)
  have hp := rpow_pos_of_pos zero_lt_two (-(3-Δ))
  have h₀ := (mul_nonneg hl.le ht).trans hu
  refine le_trans ?_ (mul_le_mul (mul_le_mul hu hw (by norm_num) h₀) (h.range x).1
    hp.le (mul_nonneg h₀ (Sphere.weight_pos _ _).le))
  rw [floor]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near
end
