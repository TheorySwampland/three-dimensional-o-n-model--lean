module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin.Bump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Definition
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The quarter-radius Kelvin test fixes a point at radius one half.
The factor left after the change of variables is one at that point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin

open QuantumFieldTheory.SpinField Critical Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Planar.Stress Planar.Stress.Geometry
open Planar.Stress.Shear.Net.Window (Atom)
open scoped Topology
open Planar.Scaling
open Planar.Stress.Multiple.Expansion.Window (placeTest placeTest_apply placeTest_compact kelvin kelvin_acts)
open Uniqueness.Rank.Radial.Wall (quarter)
open Planar.Recovery.Layer.Match.Sphere (scale_support)
open Planar.Scaling.FirstZero.Ball (integrate pull weight)
open UniqueCFT.Kelvin (Good)

variable {z : Point 2} {r : ℝ} {g : RealTest}

def transform (Δ : ℝ) (g : RealTest) : RealTest :=
  placeTest Δ quarter 0 (kelvin Δ g)

def density (Δ : ℝ) (x : Point 2) := quarter.val^Δ * radius x ^ (2 * -Δ)

theorem density_unit (Δ : ℝ) (hz : radius z = 1/2) : density Δ z = 1 := by
  rw [density,hz,show quarter.val = (1/2:ℝ)^2 by norm_num [quarter],
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 1/2)]
  norm_num

theorem density_continuous (Δ : ℝ) (hz : z ≠ 0) : ContinuousAt (density Δ) z :=
  continuousAt_const.mul (continuous_radius.continuousAt.rpow_const (.inl (radius_pos hz).ne'))

theorem Bump.good (h : Bump z r) (hz : radius z = 1/2) (hr : r < 1/16) : Good h.g :=
  ⟨h.compact,fun hx => (h.inside hz hr hx).1 rfl⟩

theorem Bump.window (h : Bump z r) (hz : radius z = 1/2) (hr : r < 1/16) (Δ : ℝ) :
    Collision.Window (transform Δ h.g) := by
  have hg := h.good hz hr
  refine ⟨placeTest_compact Δ quarter 0 ((kelvin_acts Δ).good hg).1,fun x => ?_⟩
  rw [transform,placeTest_apply,kelvin_acts Δ _ hg]
  exact mul_nonneg (Real.rpow_nonneg quarter.property.le _)
    (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (h.nonneg _))

private theorem singleton_integral (F : Point 2 → ℝ) :
    (∫ x : Config 2 1, F (x 0)) = ∫ x, F x := by
  simpa only [Fin.prod_univ_one] using!
    integral_fintype_prod_eq_prod (μ := fun _ : Fin 1 => volume) (fun _ => F)

theorem kelvin_mass (Δ : ℝ) (hg : Good g) :
    (∫ x, kelvin Δ g x) = ∫ x, radius x ^ (2 * -Δ) * g x := by
  have he := (kelvin_acts Δ).integrate_pull (n := 1) (fun _ => 1) (fun _ => g) (fun _ => hg)
  simp only [integrate,pull,FirstZero.Ball.weight,Fin.prod_univ_one,Function.comp_apply,one_mul,mul_one] at he
  rw [← singleton_integral (kelvin Δ g),
    ← singleton_integral (fun x => radius x ^ (2 * -Δ) * g x)]
  exact he

private theorem place_mass (Δ : ℝ) (t : Spacing) (f : RealTest) :
    (∫ x, placeTest Δ t 0 f x) = t.val^Δ * ∫ x, f x := by
  have hd : Module.finrank ℝ (Point 2) = 3 := by norm_num [Point]
  simp_rw [placeTest_apply,sub_zero]
  change (∫ x, t.val^(Δ-3) * f (t.val⁻¹ • x)) = _
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume f _
    (hR := (inv_pos.mpr t.property).le),hd,inv_pow,inv_inv,smul_eq_mul,
    ← mul_assoc,Real.rpow_sub t.property]
  norm_num
  rw [div_mul_cancel₀ _ (pow_ne_zero 3 t.property.ne')]
  exact .inl rfl

theorem transform_mass (Δ : ℝ) (hg : Good g) :
    (∫ x, transform Δ g x) = ∫ x, density Δ x * g x := by
  rw [transform,place_mass,kelvin_mass Δ hg,← integral_const_mul]
  simp only [density,mul_assoc]

theorem transform_support (Δ : ℝ) (hg : Good g) {x : Point 2}
    (hx : x ∈ tsupport ⇑(transform Δ g)) :
    ∃ y ∈ tsupport ⇑g, quarter.val • UniqueCFT.Kelvin.inv y = x := by
  obtain ⟨_,hy,rfl⟩ := scale_support Δ quarter ((kelvin_acts Δ).good hg).1 hx
  obtain ⟨y,hy₀,rfl⟩ := (kelvin_acts Δ).support hg hy
  exact ⟨y,hy₀,rfl⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin
end
