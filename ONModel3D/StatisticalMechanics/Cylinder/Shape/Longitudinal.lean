module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Thermodynamics
public import ONModel3D.StatisticalMechanics.FixedCenter.Derivative
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Laplace
import Mathlib.Tactic

/-! Physical derivatives at the common scaled field and the total longitudinal susceptibility. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (fieldLaw fieldFactor total)
open FixedCenter.Large (prismMap)

variable {N L : ℕ+} {β ρ m : ℝ} {r : ℕ} [NeZero r]

def scaleField (L : ℕ+) (ρ m : ℝ) := ρ / (m * (L.val : ℝ)^2)

abbrev ensemble (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ) :=
  (fieldLaw β (prismMap (r * L.val) L.val) (0 : Fin N) (field L ρ m t)).toMeasure

def velocity (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ) :=
  scaleField L ρ m * ∫ σ, total 0 σ ∂ensemble N L β ρ m r t

def longitudinal (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ) :=
  scaleField L ρ m ^ 2 * variance (total 0) (ensemble N L β ρ m r t)

theorem field_deriv (L : ℕ+) (ρ m t : ℝ) :
    HasDerivAt (field L ρ m) (scaleField L ρ m) t := by
  exact (((hasDerivAt_id' t).const_mul ρ).div_const _).congr_deriv
    (by rw [mul_one]; rfl)

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (continuous_total integral_fieldLaw fieldFactor_pos)

variable {T : Type} [AddCommGroup T] [Fintype T]

theorem factor_deriv (i : Fin N) (β : ℝ) (q : Site →+ T) (h : ℝ) :
    HasDerivAt (fun x => Real.log (fieldFactor β q i x))
      (∫ σ, total i σ ∂(fieldLaw β q i h).toMeasure) h := by
  have hd : HasDerivAt (fieldFactor β q i)
      (∫ σ, total i σ * Real.exp (h * total i σ) ∂(PhaseDiagram.torusLaw N β q).toMeasure) h := by
    unfold fieldFactor
    simpa only [ContinuousMap.coe_mk, one_mul] using
      PhaseDiagram.Laplace.hasDerivAt_integral (PhaseDiagram.torusLaw N β q).toMeasure
        ⟨fun _ => 1, continuous_const⟩ ⟨total i, continuous_total i T⟩ h
  rw [integral_fieldLaw]
  exact hd.log (fieldFactor_pos β q i h).ne'

theorem total_deriv (i : Fin N) (β : ℝ) (q : Site →+ T) (h : ℝ) :
    HasDerivAt (fun x => ∫ σ, total i σ ∂(fieldLaw β q i x).toMeasure)
      (variance (total i) (fieldLaw β q i h).toMeasure) h := by
  have hd := FixedCenter.hasDerivAt_tilted_integral (PhaseDiagram.torusLaw N β q).toMeasure
    (continuous_total i T) (continuous_total i T) h
  exact hd.congr_deriv (covariance_self (continuous_total i T).measurable.aemeasurable)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
