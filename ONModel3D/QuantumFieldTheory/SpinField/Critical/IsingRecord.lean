module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.OneComponent
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Record
import ONModel3D.StatisticalMechanics.Ising.Critical
import ONModel3D.StatisticalMechanics.Ising.Free
import NonzeroQFT.BalancedLowerActual
import NonzeroQFT.SelectionSymmetry

/-! The scalar correlation bounds at the identified threshold. The positive
reflected pairing is a projection of the joint result using Ising I. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.OneComponent

open MeasureTheory Filter QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.Ising
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (spinValue spinCorrelation boxSusceptibility boxSusceptibility_linear_lower_critical reflectTest)

variable {ν : ProbabilityMeasure (SpinConfiguration 1)}

private theorem spinCorrelation_eq (hf : IsFreeBoundaryState (criticalBeta 1) ν) (x : Site) :
    spinCorrelation (scalarState hf) x = spinTwoPoint ν x := by
  have hc (y : Site) : Continuous fun σ : Site → Bool => spinValue σ y :=
    (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℝ) else -1)).comp
      (continuous_apply y)
  have hp : Continuous fun σ : Site → Bool => spinValue σ 0 * spinValue σ x :=
    (hc 0).mul (hc x)
  change (∫ σ, spinValue σ 0 * spinValue σ x ∂(lawEquiv ν).toMeasure) = _
  rw [integral_lawEquiv ν hp]
  simp only [spinValue, coordinate_decode, spinTwoPoint, inner_one]

theorem cubic (hf : IsFreeBoundaryState (criticalBeta 1) ν) : HasCubicTwoPoint ν := by
  constructor
  · intro x i
    rw [← spinCorrelation_eq hf, ← spinCorrelation_eq hf]
    exact ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState.spinCorrelation_swap (scalarState hf) x i
  · intro x i
    rw [← spinCorrelation_eq hf, ← spinCorrelation_eq hf]
    exact ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState.spinCorrelation_reflect (scalarState hf) x i

theorem linear_growth (hf : IsFreeBoundaryState (criticalBeta 1) ν) (n : ℕ) :
    (n : ℝ) / 6 ≤ susceptibility ν n := by
  have he := boxSusceptibility_linear_lower_critical (scalarState hf) n
  unfold boxSusceptibility at he
  simp only [spinCorrelation_eq hf] at he
  exact he

/-- On some mesh subsequence the limiting Euclidean covariance is
nonzero away from the diagonal, before any reconstruction is selected. -/
theorem exists_reflected_subseq :
    ∃ (ν : ProbabilityMeasure (SpinConfiguration 1)) (z : Spacing → Spacing)
      (F : Spacing → SpinConfiguration 1 → Field 1) (a : ℕ → Spacing) (μ : FieldLaw 1),
      IsCriticalSpinState ν ∧ IsLatticeField z F ∧ Vanishing a ∧
      HasFieldLimit atTop (fun j => ν.map (F (a j))) μ ∧
      ∃ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) ∧
        tsupport (f : Point 2 → ℝ) ⊆ {x | 0 < x 0} ∧
        ∀ i : Fin (1 : ℕ+), 0 < ∫ ω, ω (componentTest i (reflectTest f)) *
          ω (componentTest i f) ∂μ.toMeasure := by
  obtain ⟨ν,hp,F,hν,_,_,_,hF,_,a,μ,_,ha,hl,_,_,_,hpair⟩ := exists_joint_subseq
  exact ⟨ν,varianceUnit ν hp.twoPoint_nonneg,F,a,μ,hν,hF,ha,hl,hpair⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.OneComponent
end
