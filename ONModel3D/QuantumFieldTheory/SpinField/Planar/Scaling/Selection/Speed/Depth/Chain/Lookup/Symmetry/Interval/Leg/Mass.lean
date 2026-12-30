module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Outside
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Flow
import Mathlib.Tactic.Ring

/-! The exterior test has unit pairing with the physical
two-point kernel at the origin. The Kelvin Jacobian and the
radial scale cancel, including the factor in the probe. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

open Critical MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open Stress.Geometry (radius_smul)
open Stress.Multiple.Expansion.Window (kelvin kelvin_acts placeTest_zero)
open Selection.Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedKernel)
open FirstZero.Ball (pull integrate)

variable {d Δ : ℝ} {Q : FieldLaw 2} (a : Detector d)

theorem Detector.inverted_mass (Δ : ℝ) :
    (∫ x, kelvin Δ a.test x * Critical.Interaction.radius x ^ (-(2*Δ))) = 1 := by
  let f := kelvin Δ a.test
  have hg : UniqueCFT.Kelvin.Good a.test := ⟨a.compact,a.away⟩
  have hc : UniqueCFT.Kelvin.Good f := (kelvin_acts Δ).good hg
  have ht := (kelvin_acts Δ).integrate_pull (fun _ : Config 2 1 => 1)
    (fun _ => f) (fun _ => hc)
  have hh : kelvin Δ f = a.test := (kelvin_acts Δ).twice hg
  simp only [integrate,pull,FirstZero.Ball.weight,Fin.prod_univ_one,Function.comp_apply,hh,
    mul_one,one_mul,mul_neg] at ht
  have he (g : Point 2 → ℝ) : (∫ x : Config 2 1, g (x 0)) = ∫ x, g x :=
    (volume_preserving_piUnique (fun _ : Fin 1 => Point 2)).integral_comp' g
  rw [he a.test,a.mass,he (fun x => Critical.Interaction.radius x ^ (-(2*Δ)) * f x)] at ht
  exact (integral_congr_ae (.of_forall fun _ => mul_comm _ _)).trans ht.symm

private theorem scaling (r : Spacing) (Δ : ℝ) :
    r.val^Δ * r.val^(Δ-3) * r.val^(-(2*Δ)) = (r.val^3)⁻¹ := by
  rw [← Real.rpow_add r.property,← Real.rpow_add r.property,
    show Δ+(Δ-3)+ -(2*Δ) = -(3:ℝ) by ring,Real.rpow_neg r.property.le,Real.rpow_ofNat]

theorem Detector.normalization (Δ : ℝ) :
    (∫ x, a.probe Δ x * Critical.Interaction.radius x ^ (-(2*Δ))) = 1 := by
  let g (x : Point 2) := a.probe Δ x * Critical.Interaction.radius x ^ (-(2*Δ))
  have he (x : Point 2) :
      g (ball.val • x) = (ball.val^3)⁻¹ *
        (kelvin Δ a.test x * Critical.Interaction.radius x ^ (-(2*Δ))) := by
    simp only [g,Detector.probe,smul_apply,smul_eq_mul,Detector.window,placeTest_zero,weight,
      Stress.Geometry.interaction_radius,radius_smul ball.property.le]
    have hx : 0 ≤ QFTInfra.Foundation.radius x := Real.sqrt_nonneg _
    rw [Real.mul_rpow ball.property.le hx,← scaling ball Δ]
    ac_rfl
  have h : (∫ x, g (ball.val • x)) = (ball.val^3)⁻¹ * 1 := by
    simp_rw [he]
    rw [integral_const_mul,a.inverted_mass]
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  rw [Measure.integral_comp_smul_of_nonneg volume g ball.val (hR := ball.property.le),
    hd,smul_eq_mul] at h
  exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ ball.property.ne')) h

theorem Detector.normalized_pair (s : System Q Δ) (i j : Fin 2) :
    (∫ x, a.probe Δ x * normalizedKernel Q 2 ![i,j] ![x,0]) = if i = j then 1 else 0 := by
  have he : (∫ x, a.probe Δ x * normalizedKernel Q 2 ![i,j] ![x,0]) =
      ∫ x, a.probe Δ x * (if i = j then Critical.Interaction.radius x ^ (-(2*Δ)) else 0) := by
    refine integral_congr_ae ?_
    filter_upwards [volume.ae_ne (0 : Point 2)] with x hx
    rw [s.geometry.pair i j x 0 hx,sub_zero,neg_mul]
    rfl
  rw [he]
  by_cases hij : i = j
  · simp only [ite_eq_left hij,a.normalization]
  · simp only [ite_eq_right hij,mul_zero,integral_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
