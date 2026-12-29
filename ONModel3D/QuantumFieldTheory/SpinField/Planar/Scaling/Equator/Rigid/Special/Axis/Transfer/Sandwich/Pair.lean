module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Continuity
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Continuity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Hankel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Boost
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.Ring

/-! Covariances of plane-smeared spin fields decay with the time spacing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical Critical.Interaction MeasureTheory NonGaussian
open Critical.Rotation (Plane)
open NonGaussian.Harmonic.Spectrum (place place_sq)

private theorem sliceRadius_sq (u v : ℝ) (z : Plane × Plane) :
    sliceRadius u v z ^ 2 = (u-v)^2 + ‖z.1-z.2‖^2 := by
  unfold sliceRadius
  rw [← Reading.event.symm.map_sub]
  change radius (place (u-v) (z.1-z.2)) ^ 2 = _
  rw [Collision.radius_eq_length,place_sq]

private theorem abs_le_sliceRadius (t : ℝ) (z : Plane × Plane) :
    |t| ≤ sliceRadius 0 t z := by
  apply (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ sliceRadius 0 t z by
    unfold sliceRadius
    rw [Collision.radius_eq_length]
    exact norm_nonneg _)).mp
  rw [sq_abs,sliceRadius_sq,zero_sub,neg_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {ψ : Plane → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

include hν hS hp hQ

theorem planePair_nonneg (hψ : ∀ x, 0 ≤ ψ x) (t : ℝ) : 0 ≤ planePair Q ψ ψ t := by
  unfold planePair
  apply integral_nonneg_of_ae
  filter_upwards [plane_ae_ne] with z hz
  have hd := slice_separated 0 t hz
  have hr : 0 < sliceRadius 0 t z := Collision.radius_pos (sub_ne_zero.mpr hd)
  have hk : sliceKernel Q 0 t z = line Q (sliceRadius 0 t z) :=
    Rigid.radial hν hS hp hQ hd
  change 0 ≤ sliceKernel Q 0 t z * ψ z.1 * ψ z.2
  rw [hk]
  exact mul_nonneg (mul_nonneg (line_order hν hS hp hQ hr le_rfl).1 (hψ _)) (hψ _)

theorem planePair_time_bound
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hn : ∀ x, 0 ≤ ψ x)
    {t : ℝ} (ht : t ≠ 0) :
    planePair Q ψ ψ t ≤ (∫ x, ψ x)^2 * line Q |t| := by
  let C := line Q |t|
  have hi : Integrable ψ := hψ.integrable_of_hasCompactSupport hc
  have hprod : Integrable (fun z : Plane × Plane => ψ z.1 * ψ z.2) := by
    rw [Measure.volume_eq_prod]
    exact hi.mul_prod hi
  calc
    _ ≤ ∫ z : Plane × Plane, C * (ψ z.1 * ψ z.2) := by
      unfold planePair
      refine integral_mono (planePair_integrable hν hS hp hQ hψ hψ hc hc 0 t)
        (hprod.const_mul C) fun z => ?_
      have hd' : Reading.event.symm (0,z.1) ≠ Reading.event.symm (t,z.2) :=
        fun he => ht (congrArg Prod.fst (Reading.event.symm.injective he)).symm
      have hr := abs_le_sliceRadius t z
      have ht₀ := abs_pos.mpr ht
      have hk : sliceKernel Q 0 t z = line Q (sliceRadius 0 t z) :=
        Rigid.radial hν hS hp hQ hd'
      change sliceKernel Q 0 t z * ψ z.1 * ψ z.2 ≤ C * (ψ z.1 * ψ z.2)
      rw [hk,mul_assoc]
      exact mul_le_mul_of_nonneg_right (line_order hν hS hp hQ ht₀ hr).2
        (mul_nonneg (hn _) (hn _))
    _ = _ := by
      rw [integral_const_mul,Measure.volume_eq_prod,integral_prod_mul]
      unfold C
      ring

theorem planePair_step_bound
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hn : ∀ x, 0 ≤ ψ x)
    {s : ℝ} (hs : 0 < s) {i j : ℕ} (hij : i ≠ j) :
    planePair Q ψ ψ ((s+2*s*(j:ℝ))-(s+2*s*(i:ℝ))) ≤
      (∫ x, ψ x)^2 * (if (j:ℤ)-i = 0 then 0 else line Q (2*s*|(((j:ℤ)-i : ℤ) : ℝ)|)) := by
  have he : (s+2*s*(j:ℝ))-(s+2*s*(i:ℝ)) = (2*s)*((j:ℝ)-i) := by ring
  have hs' := mul_pos two_pos hs
  have hij' : (j:ℝ) ≠ i := by exact_mod_cast hij.symm
  rw [he,ite_eq_right (sub_ne_zero.mpr (by exact_mod_cast hij.symm)),Int.cast_sub,
    Int.cast_natCast,Int.cast_natCast]
  refine (planePair_time_bound hν hS hp hQ hψ hc hn
    (mul_ne_zero hs'.ne' (sub_ne_zero.mpr hij'))).trans_eq ?_
  rw [abs_mul,abs_of_pos hs']

theorem planePair_le_equal_time
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hn : ∀ x, 0 ≤ ψ x) (t : ℝ) :
    planePair Q ψ ψ t ≤ planePair Q ψ ψ 0 := by
  unfold planePair
  refine integral_mono_ae (planePair_integrable hν hS hp hQ hψ hψ hc hc 0 t)
    (planePair_integrable hν hS hp hQ hψ hψ hc hc 0 0) ?_
  filter_upwards [plane_ae_ne] with z hz
  have h0 := slice_separated 0 0 hz
  have ht := slice_separated 0 t hz
  have hr : 0 < sliceRadius 0 0 z := Collision.radius_pos (sub_ne_zero.mpr h0)
  have hR : sliceRadius 0 0 z ≤ sliceRadius 0 t z := by
    have hr' : 0 < sliceRadius 0 t z := Collision.radius_pos (sub_ne_zero.mpr ht)
    apply (sq_le_sq₀ hr.le hr'.le).mp
    rw [sliceRadius_sq,sliceRadius_sq,sub_self,zero_pow two_ne_zero,zero_add]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hk₀ : sliceKernel Q 0 0 z = line Q (sliceRadius 0 0 z) :=
    Rigid.radial hν hS hp hQ h0
  have hk : sliceKernel Q 0 t z = line Q (sliceRadius 0 t z) :=
    Rigid.radial hν hS hp hQ ht
  change sliceKernel Q 0 t z * ψ z.1 * ψ z.2 ≤ sliceKernel Q 0 0 z * ψ z.1 * ψ z.2
  rw [hk,hk₀,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_right (line_order hν hS hp hQ hr hR).2
    (mul_nonneg (hn _) (hn _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
