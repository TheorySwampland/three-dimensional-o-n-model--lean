module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Zone.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Zone.Packet
import Mathlib.Tactic.Module

/-! The initial test uses plane units. The two mixed replica orders
combine into alternating products only after their symmetrization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open StatisticalMechanics.PhaseDiagram
open Thermal.Infrared.Replica.Matching (charge)
open NonGaussian (twoPoint betaChi)
open NonGaussian.Dipole (corr)
open Thermal.Dose
namespace Lattice

variable {α M : ℝ} {ν : Thermal.Bond.State}

namespace Zone

variable (Z : Zone) {κ : Location → ℝ}

def planeWeight (α Δ : ℝ) (κ : Location → ℝ) (p : ↥Z.site) :=
  κ p.val / (((Z.pair α).sheet p).mass Δ)^2

theorem plane_continuous (α Δ : ℝ) (hκ : Continuous κ) :
    Continuous (Z.planeWeight α Δ κ) :=
  (hκ.comp continuous_subtypeVal).div ((Z.pair_mass_continuous α Δ).pow 2)
    (fun p => pow_ne_zero _ (sheet_mass_pos Δ ((Z.pair α).sheet p)).ne')

theorem one_unscaled (K : Kernel 2) (α Δ : ℝ) (hκ : Continuous κ) (a : Sheet) (z : ↥Z.site) :
    (Z.one α (Z.plane_continuous α Δ hκ)).unscaled a K Δ z = κ z.val • Initial.linear K Δ a z.val := by
  have hp := sheet_mass_pos Δ ((Z.pair α).sheet z)
  have he : Z.planeWeight α Δ κ z *
      (((Z.pair α).sheet z).mass Δ * ((Z.pair α).sheet z).mass Δ) = κ z.val := by
    rw [planeWeight,← sq,div_mul_cancel₀ _ (pow_ne_zero _ hp.ne')]
  rw [Packet.unscaled]
  change (Z.planeWeight α Δ κ z *
      (((Z.pair α).sheet z).mass Δ * ((Z.pair α).sheet z).mass Δ)) • _ = _
  rw [he]
  rfl

private theorem factors {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a b : ℝ) :
    a / x^2 * (b / y^2) * (x*y * (x*y)) = a*b := by
  rw [div_mul_div_comm,← mul_pow,← sq,div_mul_cancel₀ _ (pow_ne_zero _ (mul_pos hx hy).ne')]

theorem twin_unscaled (K : Kernel 2) (hα : 0 < α) (hu : α < 3/2) (Δ : ℝ)
    (hκ : Continuous κ) (a : Sheet) (b : Bool) (u : ↥Z.clear) :
    (Z.twin hα hu (Z.plane_continuous α Δ hκ) b).unscaled a K Δ u =
      (κ u.val.1 * κ u.val.2) •
        raw K Δ a (four u.val) (signs4 b) (four u.val) (signs4 (!b)) := by
  let v : ↥Z.site := ⟨u.val.1,u.property.1.1⟩
  let w : ↥Z.site := ⟨u.val.2,u.property.1.2⟩
  rw [Packet.unscaled]
  change (Z.planeWeight α Δ κ v * Z.planeWeight α Δ κ w *
    (((Z.quad α b).sheet u).mass Δ * ((Z.quad α (!b)).sheet u).mass Δ)) • _ = _
  rw [Z.quad_mass,Z.quad_mass,planeWeight,planeWeight,
    factors (sheet_mass_pos Δ ((Z.pair α).sheet v)) (sheet_mass_pos Δ ((Z.pair α).sheet w))]
  rfl

theorem twin_mix (K : Kernel 2) (hα : 0 < α) (hu : α < 3/2) (Δ : ℝ)
    (hκ : Continuous κ) (a : Sheet) (u : ↥Z.clear) :
    (κ u.val.1 * κ u.val.2) • Initial.quadratic K Δ a u.val = (1/2:ℝ) •
      ((Z.twin hα hu (Z.plane_continuous α Δ hκ) true).unscaled a K Δ u +
       (Z.twin hα hu (Z.plane_continuous α Δ hκ) false).unscaled a K Δ u) := by
  rw [Z.twin_unscaled K hα hu Δ hκ, Z.twin_unscaled K hα hu Δ hκ]
  simp only [Initial.quadratic,Initial.piece,Double.wedge,raw,Bool.not_true,Bool.not_false]
  module

end Zone

end Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
