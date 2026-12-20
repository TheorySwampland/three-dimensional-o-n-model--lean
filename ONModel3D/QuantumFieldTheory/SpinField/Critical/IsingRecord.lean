module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.OneComponent
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reflected
import ONModel3D.StatisticalMechanics.Ising.Critical
import ONModel3D.StatisticalMechanics.Ising.Free
import NonzeroQFT.BalancedLowerActual
import NonzeroQFT.SelectionSymmetry

/-! A positive separated-time pairing in the one-dimensional spin model,
using the linear growth theorem at the identified bulk threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.OneComponent

open MeasureTheory Filter QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.Ising
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (spinValue spinCorrelation boxSusceptibility boxSusceptibility_linear_lower_critical reflectTest)

variable {ν : ProbabilityMeasure (SpinConfiguration 1)}

/-- Transport the same law, including the exact convention for the
critical inverse temperature. -/
private def asIsing (hf : IsFreeBoundaryState (criticalBeta 1) ν) :
    ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState :=
  ⟨lawEquiv ν, by rw [criticalBeta_one] at hf; exact boolean_of_free hf⟩

private theorem spinCorrelation_eq (hf : IsFreeBoundaryState (criticalBeta 1) ν) (x : Site) :
    spinCorrelation (asIsing hf) x = spinTwoPoint ν x := by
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
    exact (asIsing hf).spinCorrelation_swap x i
  · intro x i
    rw [← spinCorrelation_eq hf, ← spinCorrelation_eq hf]
    exact (asIsing hf).spinCorrelation_reflect x i

theorem linear_growth (hf : IsFreeBoundaryState (criticalBeta 1) ν) (n : ℕ) :
    (n : ℝ) / 6 ≤ susceptibility ν n := by
  have he := boxSusceptibility_linear_lower_critical (asIsing hf) n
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
  obtain ⟨ν,hν,hf,hpos,hpr⟩ := exists_state
  let z := varianceUnit ν hpos.twoPoint_nonneg
  have hF := isLatticeField (N := 1) z
  have hu := unbounded_sq_ratio (χ := susceptibility ν) (c := 1/6) (by norm_num)
    (fun n _ => by simpa only [one_div, inv_mul_eq_div] using linear_growth hf n)
  obtain ⟨r,hr,hp,hd⟩ := exists_half_drop _ (susceptibility_pos hpos.twoPoint_nonneg) hu
  let a (j : ℕ) := reciprocal (r j) (hp j)
  obtain ⟨k,μ,hk,hl⟩ := hpr.exists_fieldLimit_subseq hν.stationary hF a
  exact ⟨ν,z,_,a ∘ k,μ,hν,hF,(vanishing_reciprocal hr hp).subseq hk,hl,
    positive_reflected_limit hν.symmetric hν.stationary hF (cubic hf)
      (hr.comp hk) (fun j => hp (k j)) (fun j => hd (k j)) hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.OneComponent
end
