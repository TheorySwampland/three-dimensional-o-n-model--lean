module

public import ONModel3D.StatisticalMechanics.ExternalField.Statement
public import Mathlib.MeasureTheory.Measure.Tilted

/-! The finite-volume law in a homogeneous field as a probability
measure on patterns. Its integrals are the quotients of the definition,
and for zero exterior vectors they are the means of the free action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Upper

open Filter MeasureTheory
open scoped InnerProductSpace Topology

variable {N : ℕ+}

/-- Exponent of the homogeneous field inside the region. -/
def fieldEnergy (e : Spin N) (h : ℝ) (Λ : Finset Site) (η : Pattern N Λ) : ℝ :=
  h * ∑ i, ⟪e.val, (η i).val⟫_ℝ

theorem continuous_fieldEnergy (e : Spin N) (h : ℝ) (Λ : Finset Site) :
    Continuous (fieldEnergy e h Λ) :=
  continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_const.inner (𝕜 := ℝ) (continuous_subtypeVal.comp (continuous_apply i)))

def patternField (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site) (b : Site → SpinSpace N) :
    ProbabilityMeasure (Pattern N Λ) :=
  ⟨(patternLaw β Λ b).toMeasure.tilted (fieldEnergy e h Λ),
    isProbabilityMeasure_tilted ((continuous_fieldEnergy e h Λ).rexp.integrable_of_hasCompactSupport
      (.of_compactSpace _))⟩

theorem integral_patternField (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site)
    (b : Site → SpinSpace N) (F : Pattern N Λ → ℝ) :
    ∫ η, F η ∂(patternField β e h Λ b).toMeasure = fieldExpectation β e h Λ b F := by
  rw [patternField,ProbabilityMeasure.coe_mk,integral_tilted]
  change _ = finiteExpectation β Λ b (fun η => F η * Real.exp (fieldEnergy e h Λ η)) /
    finiteExpectation β Λ b (fun η => Real.exp (fieldEnergy e h Λ η))
  rw [← integral_patternLaw,← integral_patternLaw,← integral_div]
  apply integral_congr_ae
  filter_upwards with η
  rw [smul_eq_mul,mul_comm,mul_div_assoc]

/-- The normalizing constant of the bond weight cancels. -/
theorem fieldExpectation_quotient (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site)
    (b : Site → SpinSpace N) (F : Pattern N Λ → ℝ) :
    fieldExpectation β e h Λ b F =
      (∫ η, F η * (Real.exp (fieldEnergy e h Λ η) * weight β Λ b η) ∂reference N Λ) /
        ∫ η, Real.exp (fieldEnergy e h Λ η) * weight β Λ b η ∂reference N Λ := by
  change finiteExpectation β Λ b (fun η => F η * Real.exp (fieldEnergy e h Λ η)) /
    finiteExpectation β Λ b (fun η => Real.exp (fieldEnergy e h Λ η)) = _
  simp only [finiteExpectation,mul_assoc]
  exact div_div_div_cancel_right₀ (partition_pos β Λ b).ne' _ _

theorem source_axial (e : Fin N) (h : ℝ) (Λ : Finset Site) (η : Pattern N Λ) :
    source Λ (axial e h) 0 η = fieldEnergy (unit e) h Λ η := by
  simp [source,axial,fieldEnergy,unit,Finset.mul_sum,EuclideanSpace.inner_single_left]

theorem exp_action_axial (β : ℝ) (e : Fin N) (h : ℝ) (Λ : Finset Site) (η : Pattern N Λ) :
    Real.exp (action β Λ (axial e h) 0 η) =
      Real.exp (fieldEnergy (unit e) h Λ η) * weight β Λ 0 η := by
  rw [action,source_axial,add_comm,Real.exp_add]
  rfl

theorem fieldExpectation_free (β : ℝ) (e : Fin N) (h : ℝ) (Λ : Finset Site)
    (F : Pattern N Λ → ℝ) :
    fieldExpectation β (unit e) h Λ 0 F = LeeYang.mean (action β Λ (axial e h) 0) F := by
  rw [fieldExpectation_quotient,LeeYang.mean,LeeYang.partition]
  simp only [exp_action_axial]

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Upper
end
