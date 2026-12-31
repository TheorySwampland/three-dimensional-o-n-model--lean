module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Window.Lattice
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform envelopes for the original dipole and for translating
both legs by one site. Differentiation costs one inverse mesh spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Window

open QuantumFieldTheory.SpinField Critical Planar.Scaling Thermal
open Bond.Single.Germ (price legWeight)
open Planar.Stress.Fixed.Construction.Displacement (step_mem)
open Planar.Stress.Fixed.Construction.Displacement renaming step → axisStep
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open QFTInfra.Foundation (Point)

def width (f : RealTest) := max (SchwartzMap.seminorm ℝ 0 0 f) (SchwartzMap.seminorm ℝ 0 1 f)

def envelope (H : Infrared.Dipole) := 2 * width H.1 * width H.2

theorem width_nonneg (f : RealTest) : 0 ≤ width f :=
  (apply_nonneg (SchwartzMap.seminorm ℝ 0 0) f).trans (le_max_left _ _)

theorem envelope_nonneg (H : Infrared.Dipole) : 0 ≤ envelope H :=
  mul_nonneg (mul_nonneg (by norm_num) (width_nonneg _)) (width_nonneg _)

private theorem lipschitz (f : RealTest) (x y : Point 2) :
    |f x - f y| ≤ width f * ‖x - y‖ := by
  have hd (v : Point 2) : ‖fderiv ℝ f v‖ ≤ width f := by
    have hi := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f 1 v
    rw [norm_iteratedFDeriv_one] at hi
    exact hi.trans (le_max_right _ _)
  rw [← Real.norm_eq_abs]
  exact (convex_univ : Convex ℝ (Set.univ : Set (Point 2))).norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ => f.differentiableAt) (fun v _ => hd v) (Set.mem_univ y) (Set.mem_univ x)

variable {s : ℕ} (z : Spacing → Spacing) (hs : 0 < s)

private theorem leg (f : RealTest) (x : Site) :
    |legWeight z (reciprocal s hs) f x| ≤
      (z (reciprocal s hs)).val / (s:ℝ)^3 * width f := by
  let a := reciprocal s hs
  rw [legWeight, abs_mul, abs_of_pos (mul_pos (pow_pos a.property _) (z a).property)]
  have he : a.val ^ 3 * (z a).val = (z a).val / (s:ℝ)^3 := by
    rw [div_eq_mul_inv, mul_comm (z a).val, ← inv_pow]
    rfl
  rw [← he]
  rw [← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    ((SchwartzMap.norm_le_seminorm ℝ f _).trans (le_max_left _ _))
    (mul_pos (pow_pos a.property _) (z a).property).le

private theorem change_leg (f : RealTest) (x : Site) (i : Fin 3) :
    |(s:ℝ) * (legWeight z (reciprocal s hs) f (-axisStep i + x) -
      legWeight z (reciprocal s hs) f x)| ≤
      (z (reciprocal s hs)).val / (s:ℝ)^3 * width f := by
  let a := reciprocal s hs
  have he : ‖latticePoint a.val (-axisStep i+x) - latticePoint a.val x‖ ≤ (s:ℝ)⁻¹ := by
    rw [show latticePoint a.val (-axisStep i+x) - latticePoint a.val x =
      latticePoint a.val (-axisStep i) by funext j; simp [latticePoint, mul_add],
      norm_sample_site, norm_neg]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg s))
      (by simpa using mem_box_norm.mp (step_mem i))
  have hw := (lipschitz f _ _).trans (mul_le_mul_of_nonneg_left he (width_nonneg f))
  rw [legWeight, legWeight, ← mul_sub, ← mul_assoc, abs_mul,
    abs_of_pos (mul_pos (Nat.cast_pos.mpr hs) (mul_pos (pow_pos a.property _) (z a).property))]
  refine (mul_le_mul_of_nonneg_left hw
    (mul_pos (Nat.cast_pos.mpr hs) (mul_pos (pow_pos a.property _) (z a).property)).le).trans_eq ?_
  change (s:ℝ) * (((s:ℝ)⁻¹)^3 * (z a).val) * _ = _
  field_simp
  exact mul_comm _ _

theorem price_le (H : Infrared.Dipole) (t : Site × Site) :
    |price z (reciprocal s hs) H t| ≤
      ((z (reciprocal s hs)).val / (s:ℝ)^3)^2 * envelope H := by
  rw [price, abs_mul]
  refine (mul_le_mul (leg z hs H.1 t.1) (leg z hs H.2 t.2) (abs_nonneg _)
    ((abs_nonneg _).trans (leg z hs H.1 t.1))).trans ?_
  rw [mul_mul_mul_comm, ← sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (width_nonneg H.1) (by norm_num : (1:ℝ) ≤ 2)) (width_nonneg _))
    (sq_nonneg _)

theorem slope_le (H : Infrared.Dipole) (i : Fin 3) (t : Site × Site) :
    |slope z s hs H i t| ≤
      ((z (reciprocal s hs)).val / (s:ℝ)^3)^2 * envelope H := by
  let a := reciprocal s hs
  let W := legWeight z a
  have he : slope z s hs H i t =
      s * (W H.1 (-axisStep i + t.1) - W H.1 t.1) * W H.2 (-axisStep i + t.2) +
      W H.1 t.1 * (s * (W H.2 (-axisStep i + t.2) - W H.2 t.2)) := by
    simp only [slope, price, W, a]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul (W H.1 t.1)]
  refine (add_le_add
    (mul_le_mul (change_leg z hs H.1 t.1 i) (leg z hs H.2 (-axisStep i + t.2)) (abs_nonneg _)
      ((abs_nonneg _).trans (change_leg z hs H.1 t.1 i)))
    (mul_le_mul (leg z hs H.1 t.1) (change_leg z hs H.2 t.2 i) (abs_nonneg _)
      ((abs_nonneg _).trans (leg z hs H.1 t.1)))).trans_eq ?_
  unfold envelope
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Window
end
