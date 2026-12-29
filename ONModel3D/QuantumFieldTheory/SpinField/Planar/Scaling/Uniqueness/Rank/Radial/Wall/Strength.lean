module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Window.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Response

/-! The unit inversion turns the exterior response into the interior
strength. The Jacobian and the two field weights are already part of
the Kelvin transport of the two test functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall

open Critical MeasureTheory Filter
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry (radius_pos interaction_radius)
open Stress.Multiple.Expansion.Window (kelvin kelvin_acts)
open UniqueCFT.Kelvin (Good positions)
open Thermal Thermal.Bond.Single
open Thermal.Infrared (Dipole)
open Thermal.Infrared.Correlation (Plane density density_eq block)
open FirstZero.Ball (Away pull integrate integrate_congr)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ e : ℝ} {H : Dipole}

def chord (Δ e : ℝ) (x : Plane) := radius (x 0 - x 1) ^ (e - 2*Δ)

def price (Δ e : ℝ) (x : Plane) := Outer.distancePower e x * chord Δ e x

theorem pull_price (Δ e : ℝ) (x : Plane) (hx : Away x) :
    pull Δ (price Δ e) x = chord Δ e x := by
  have h₀ := radius_pos (hx 0)
  have h₁ := radius_pos (hx 1)
  have hp := mul_pos h₀ h₁
  have hi : radius (positions x 0 - positions x 1) =
      radius (x 0 - x 1) / (radius (x 0) * radius (x 1)) :=
    UniqueCFT.radius_sub_inversion (hx 0) (hx 1)
  have hq (i : Fin 2) : radius (positions x i) = (radius (x i))⁻¹ :=
    UniqueCFT.Kelvin.radius_inv (hx i)
  have hw : FirstZero.Ball.weight (-Δ) x = ((radius (x 0) * radius (x 1))^(2*Δ))⁻¹ := by
    rw [FirstZero.Ball.weight,Fin.prod_univ_two,interaction_radius,interaction_radius,
      mul_neg,Real.rpow_neg h₀.le,
      Real.rpow_neg h₁.le,Real.mul_rpow h₀.le h₁.le,mul_inv]
  rw [pull,hw,price,Outer.distancePower,hq,hq,← mul_inv,Real.inv_rpow hp.le,inv_inv,
    chord,hi,Real.div_rpow (show 0 ≤ radius (x 0 - x 1) from Real.sqrt_nonneg _) hp.le,
    Real.rpow_sub hp,chord]
  have ha := Real.rpow_pos_of_pos hp e
  have hb := Real.rpow_pos_of_pos hp (2*Δ)
  field_simp

theorem invert_block (Δ : ℝ) (H : Dipole) :
    block (inverted Δ H) = kelvin Δ ∘ block H := by
  funext i
  fin_cases i <;> rfl

theorem exterior_eq (hg : Dose.Leg.Geometry K Δ) (e : ℝ) (hh : ∀ i, Good (block H i)) :
    Outer.exterior hg e (inverted Δ H) = Outer.strength hg e H := by
  have hw := ((kelvin_acts Δ).integrate_pull (price Δ e) _ hh).trans
    (integrate_congr hh (pull_price Δ e))
  rw [← invert_block] at hw
  simp only [integrate,price,chord,density_eq] at hw
  rw [Outer.exterior,Outer.strength]
  apply congrArg (‖Infrared.Channel.ground hg e‖ * ·)
  simpa only [Outer.weight,mul_assoc,mul_comm,mul_left_comm] using hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall
end
