module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Axis.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Axis.Raise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! Moving the plane differentiates a pure layer by the negative
raising operator. All derivatives are strong derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ray

open Equator.Peak.Wall.Width (output)
open Thermal.Dose.Transport.Physical (unitRadial)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical (Heats radial radial_apply)
open Filter Set
open Real (exp log)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {x y : H} {a b r s t w : ℝ}

variable [CompleteSpace H] {d e : ℝ}
local notation "T" => unitRadial J l p

variable (hh : Heats J l p) (hs : Levels (unitRadial J l p))
include hh hs

theorem reverse_derivative (hx : x ∈ layer T d) :
    HasDerivWithinAt (fun t => reverse J l p t x) (raise J l p d x - d • x) (Ioi 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 from lt_irrefl _)]
  simpa only [slope_fun_def, sub_zero, vsub_eq_sub, reverse_zero hh] using
    reverse_slope hh hs hx

private theorem plane_left (hx : x ∈ layer T d) (ha : 0 < a) :
    HasDerivWithinAt (fun t => output J l p t x)
      ((-a⁻¹) • (output J l p a (raise J l p d x) - d • output J l p a x)) (Ioo 0 a) a := by
  have hr : HasDerivAt (fun t => a/t-1) (-a⁻¹) a := by
    refine (((hasDerivAt_const a a).fun_div (hasDerivAt_id' a) ha.ne').sub_const 1).congr_deriv ?_
    field_simp
    ring
  have hm : MapsTo (fun t => a/t-1) (Ioo 0 a) (Ioi 0) :=
    fun _ ht => sub_pos.mpr ((one_lt_div ht.1).mpr ht.2)
  have hz : (0:ℝ) = a/a-1 := by rw [div_self ha.ne', sub_self]
  have hd := (reverse_derivative hh hs hx).scomp_of_eq a hr.hasDerivWithinAt hm hz
  let A := (plane J l p a).restrictScalars ℝ
  have hc := A.hasFDerivAt.comp_hasDerivWithinAt a hd
  refine (hc.congr_deriv ?_).congr (fun t ht => ?_) ?_
  · rw [map_smul, map_sub, map_smul]
    rfl
  · change output J l p t x = output J l p a (reverse J l p (a/t-1) x)
    rw [reverse_output hh ha (le_of_lt (hm ht)), add_sub_cancel, div_div_cancel₀ ha.ne']
  change output J l p a x = output J l p a (reverse J l p (a/a-1) x)
  rw [← hz, reverse_zero hh]

theorem hasDerivAt_output (hx : x ∈ layer T d) (ha : 0 < a) :
    HasDerivAt (fun t : ℝ => t^(-d) • output J l p t x)
      (-(a^(-(d+1))) • output J l p a (raise J l p d x)) a := by
  refine derivative_of_left hh ha (fun _ hb _ ht => heat_layer hh hx hb ht) ?_
  have hp := ((hasDerivAt_id' a).rpow_const (p := -d) (Or.inl ha.ne')).hasDerivWithinAt
    (s := Ioo 0 a)
  refine (hp.fun_smul (plane_left hh hs hx ha)).congr_deriv ?_
  rw [show -(d+1) = -d-1 by ring, Real.rpow_sub_one ha.ne', div_eq_mul_inv]
  module

theorem hasDerivAt_output_one (hx : x ∈ layer T d) :
    HasDerivAt (fun t : ℝ => t^(-d) • output J l p t x)
      (-output J l p 1 (raise J l p d x)) 1 := by
  simpa only [Real.one_rpow, neg_smul, one_smul] using hasDerivAt_output hh hs hx one_pos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ray
end
