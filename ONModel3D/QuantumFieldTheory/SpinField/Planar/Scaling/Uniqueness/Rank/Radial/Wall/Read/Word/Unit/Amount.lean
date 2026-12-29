module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit.Strength
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Table

/-! Converting the common component normalization back to a spin unit.
Both magnetic legs contribute their field unit, while the radius is
multiplied by four when a physical pulse enters the radial ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step
open Thermal.Infrared hiding sample
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Dipole (vacuum base)
open Thermal.Dose.Neutral.Fourier (Label)
open NonGaussian.Pairing (WordBound)
open Thermal.Crossing (Spectrum)
open Stress.Fusion.Odd (Full)
open Channel (ground)
open Wedge
open Thermal.Bond.Single
open Stress.Multiple.Expansion.Window
open Thermal.Infrared.Correlation (Plane density density_eq Active)
open Equator.Rigid (normalizedKernel normalizedLaw line)
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {μ : Spectrum} {K : Kernel 2} {Δ d e J p : ℝ}
  {x y : Magnetic K Δ} {t : ℕ → ℝ} {u : ℕ → Magnetic K Δ} {h : Geometry K Δ}

namespace Unit

open Thermal.Bond.Stationary (factor)

theorem gain_sq (Q : FieldLaw 2) : (gain Q)^2 = 2*(factor Q)^2 := by
  rw [gain,Thermal.Bond.Stationary.factor,Real.sqrt_mul zero_le_two,mul_inv,mul_pow,inv_pow,inv_pow,
    Real.sq_sqrt zero_le_two,← mul_assoc,mul_inv_cancel₀ two_ne_zero,one_mul]

theorem calibration {F C I e a b : ℝ} (ha : 0 < a) (hs : a*4=b)
    (hn : 0 < C*I) :
    a^(-e) * ((1/2:ℝ)^e * F^2 / (C*I)) *
      (b^e * (2*I*((1/2:ℝ)^e*C))) = 2*F^2 := by
  have ht := Real.rpow_pos_of_pos ha e
  have hu := Real.rpow_pos_of_pos zero_lt_two e
  have hC := left_ne_zero_of_mul hn.ne'
  have hI := right_ne_zero_of_mul hn.ne'
  subst b
  rw [one_div,Real.inv_rpow zero_le_two,Real.rpow_neg ha.le,
    Real.mul_rpow ha.le (by norm_num),
    show (4:ℝ) = 2*2 by norm_num,Real.mul_rpow zero_le_two zero_le_two]
  field_simp

variable {H : Thermal.Infrared.Dipole}

theorem amount (Q : FieldLaw 2) (g : Geometry K Δ) (hg : Valid (Correlation.block H))
    (hx : ∀ z : Plane, Good z → ⟪x,Thermal.Dose.Neutral.Dipole.plain K Δ z⟫_ℝ =
       2 * radius (z 0 - z 1)^(e-2*Δ) * ⟪x,base K Δ⟫_ℝ)
    (hu : ⟪x,base K Δ⟫_ℝ = (1/2:ℝ)^e * ‖ground g e‖)
    (hn : 0 < Outer.strength g e H) {a b : Spacing} (hs : quarter.val * b.val = a.val) :
    a.val^(-e) * (Outer.calibratedPulse Q g e H).gain *
      (b.val^e * ∑ i : Fin 2,
        ⟪x,window (magneticExtension K) Δ ![i,i] (Correlation.block H)⟫_ℝ) =
    (gain Q)^2 := by
  have hh : a.val*4=b.val := by
    change (1/4:ℝ) * b.val = a.val at hs
    linarith only [hs]
  rw [trace g hg hx,hu,gain_sq]
  exact calibration a.property hh hn

end Unit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
