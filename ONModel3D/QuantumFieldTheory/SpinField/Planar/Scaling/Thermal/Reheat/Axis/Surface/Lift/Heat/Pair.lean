module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Comparison.Margin.Plane
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Continuity
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Pair
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.Ring

/-! The radial order bounds off-diagonal plane covariances by the
strict thermal line evaluated at the time separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift

open Critical Critical.Interaction MeasureTheory
open Critical.Rotation (Plane)
open Equator.Rigid (line)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Transfer (sliceRadius sliceKernel planePair plane_ae_ne slice_separated)

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c A : ℝ}
    (hS : IsRawField S) (hg : Growth η c A) (hη : 0 < η) (hc : 0 < c)
    (hA : 0 < A) (hQ : Q ∈ family S) (hline : Strict (line Q) η) {ψ : Plane → ℝ}

include hS hg hη hc hA hQ

theorem planePair_nonneg (hψ : ∀ x, 0 ≤ ψ x) (t : ℝ) : 0 ≤ planePair Q ψ ψ t := by
  unfold planePair
  apply integral_nonneg_of_ae
  filter_upwards [plane_ae_ne] with z hz
  have hd := slice_separated 0 t hz
  have hr : 0 < sliceRadius 0 t z := Collision.radius_pos (sub_ne_zero.mpr hd)
  have hk : sliceKernel Q 0 t z = line Q (sliceRadius 0 t z) :=
    radial hS hQ hd
  change 0 ≤ sliceKernel Q 0 t z * ψ z.1 * ψ z.2
  rw [hk]
  exact mul_nonneg (mul_nonneg (order hS hg hη hc hA hQ hr le_rfl).1.le (hψ _)) (hψ _)

include hline

theorem planePair_time_bound
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hn : ∀ x, 0 ≤ ψ x)
    {t : ℝ} (ht : t ≠ 0) :
    planePair Q ψ ψ t ≤ (∫ x, ψ x)^2 * line Q |t| := by
  let C := line Q |t|
  have hi : Integrable ψ := hψ.integrable_of_hasCompactSupport hψc
  have hprod : Integrable (fun z : Plane × Plane => ψ z.1 * ψ z.2) := by
    rw [Measure.volume_eq_prod]
    exact hi.mul_prod hi
  calc
    _ ≤ ∫ z : Plane × Plane, C * (ψ z.1 * ψ z.2) := by
      unfold planePair
      refine integral_mono (Reheat.Axis.planePair_integrable hS hg hη hc hA hQ hline hψ hψ hψc hψc 0 t)
        (hprod.const_mul C) fun z => ?_
      have hd' : Reading.event.symm (0,z.1) ≠ Reading.event.symm (t,z.2) :=
        fun he => ht (congrArg Prod.fst (Reading.event.symm.injective he)).symm
      have hr := Transfer.abs_le_sliceRadius t z
      have ht₀ := abs_pos.mpr ht
      have hk : sliceKernel Q 0 t z = line Q (sliceRadius 0 t z) :=
        radial hS hQ hd'
      change sliceKernel Q 0 t z * ψ z.1 * ψ z.2 ≤ C * (ψ z.1 * ψ z.2)
      rw [hk,mul_assoc]
      exact mul_le_mul_of_nonneg_right (order hS hg hη hc hA hQ ht₀ hr).2
        (mul_nonneg (hn _) (hn _))
    _ = _ := by
      rw [integral_const_mul,Measure.volume_eq_prod,integral_prod_mul]
      unfold C
      ring

theorem planePair_step_bound
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hn : ∀ x, 0 ≤ ψ x)
    {s : ℝ} (hs : 0 < s) {i j : ℕ} (hij : i ≠ j) :
    planePair Q ψ ψ ((s+2*s*(j:ℝ))-(s+2*s*(i:ℝ))) ≤
      (∫ x, ψ x)^2 * (if (j:ℤ)-i = 0 then 0 else line Q (2*s*|(((j:ℤ)-i : ℤ) : ℝ)|)) := by
  have he : (s+2*s*(j:ℝ))-(s+2*s*(i:ℝ)) = (2*s)*((j:ℝ)-i) := by ring
  have hs' := mul_pos two_pos hs
  have hij' : (j:ℝ) ≠ i := by exact_mod_cast hij.symm
  rw [he,ite_eq_right (sub_ne_zero.mpr (by exact_mod_cast hij.symm)),Int.cast_sub,
    Int.cast_natCast,Int.cast_natCast]
  refine (planePair_time_bound hS hg hη hc hA hQ hline hψ hψc hn
    (mul_ne_zero hs'.ne' (sub_ne_zero.mpr hij'))).trans_eq ?_
  rw [abs_mul,abs_of_pos hs']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift
end
