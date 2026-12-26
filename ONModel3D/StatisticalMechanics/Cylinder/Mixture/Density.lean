module

public import ONModel3D.StatisticalMechanics.Cylinder.Mixture.Model

/-! Normalize the Gaussian reference density for all retained coordinates simultaneously. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mixture

open MeasureTheory Filter Real
open Mehler (Label)
open Shape (coefficient theta d B widths)
open scoped Topology ComplexConjugate BoundedContinuousFunction

variable {N L : ℕ+} {r R M : ℕ} {ρ β A : ℝ} {S : Finset Label}

open FixedCenter.Four
open Truncation (Space)
open scoped ENNReal

theorem oscillators_eq (N : ℕ+) (S : Finset Label) (hr : 0 < r) (hR : 0 < R) :
    oscillators N S r R = (Ratio.reference N S).withDensity
      (fun z => ENNReal.ofReal (block r R z)) := by
  let u := fun k : ↥S => Mehler.half r k.val.val
  let v := fun k : ↥S => Mehler.half R k.val.val
  let h := fun (k : ↥S) (p : Ratio.Space N) => ENNReal.ofReal (Mehler.joint (u k) (v k) p)
  have hh (k) : Measurable (h k) :=
    (Mehler.continuous_joint (u k) (v k)).measurable.ennreal_ofReal
  have hp : ∀ k : ↥S, IsProbabilityMeasure ((Ratio.base N).withDensity (h k)) :=
    fun k => Mehler.law_probability _ (Mehler.half_mem hr _) (Mehler.half_mem hR _)
  have he := Stiffness.Predict.pi_withDensity (μ := fun _ : ↥S => Ratio.base N) hh
  refine he.trans ?_
  apply congrArg (Measure.withDensity (Ratio.reference N S))
  funext z
  unfold block
  rw [ENNReal.ofReal_prod_of_nonneg (fun k _ =>
    (Mehler.joint_pos (Mehler.half_mem hr _) (Mehler.half_mem hR _) _).le)]

theorem model_eq (N : ℕ+) (S : Finset Label) (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 < R) :
    model N S ρ r R = (Truncation.reference N S).withDensity
      (fun z => ENNReal.ofReal (density ρ r R z)) := by
  have := Ratio.borel N S
  have hz : Noise.gaussian (0 : Rotor.Field N) (ZeroMode.joint ρ r R).toNNReal =
      volume.withDensity (fun z => ENNReal.ofReal (radial ρ r R z)) :=
    (Mehler.pdf_density (ZeroMode.joint_pos hρ hr hR) _).measure
  rw [model, oscillators_eq N S hr hR, hz,
    prod_withDensity (continuous_radial N ρ r R).measurable.ennreal_ofReal
      (continuous_block N S r R).measurable.ennreal_ofReal]
  simp only [density, ENNReal.ofReal_mul (radial_pos hρ hr hR _).le]

theorem density_integral (S : Finset Label) (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 < R)
    (f : Space N S → ℝ) :
    (∫ p, f p ∂model N S ρ r R) =
      ∫ p, f p * density ρ r R p ∂Truncation.reference N S := by
  have := Reading.borel_space N S
  rw [model_eq N S hρ hr hR]
  exact Periodic.density_integral _ (continuous_density N S ρ r R).measurable
    (fun z => (mul_pos (radial_pos hρ hr hR z.1) (block_pos hr hR z.2)).le) f

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mixture
end
