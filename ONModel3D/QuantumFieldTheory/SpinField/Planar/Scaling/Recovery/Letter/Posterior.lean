module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Likelihood

/-! A finite word and its spin posterior average to the actual
experiment in which each tile samples its own letter. All word
probabilities are positive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Sensor

open MeasureTheory ProbabilityTheory Stress.Fixed.Gap.Report
open scoped ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {c : Site} {L n : ℕ} {P : Sensor A c L} {ν : ProbabilityMeasure Ω}
    {ρ : Measure (Word A n)}

def Records (P : Sensor A c L) (ν : ProbabilityMeasure Ω) (ρ : Measure (Word A n)) : Prop :=
  ∀ y, ρ.real {y} = P.mass ν y

theorem Records.average [IsProbabilityMeasure ρ] (hr : P.Records ν ρ)
    {F : Word A n × Ω → ℝ} {B : ℝ} (hf : Test F B) :
    (∫ p, F p ∂ρ ⊗ₘ P.posterior ν n) = ∫ σ, ∫ y, F (y,σ) ∂P.draw n σ ∂ν.toMeasure := by
  rw [Measure.integral_compProd (hf.integrable _),integral_fintype Integrable.of_finite]
  have hi (y : Word A n) (_ : y ∈ Finset.univ) :
      Integrable (fun σ => P.weight y σ * F (y,σ)) ν.toMeasure :=
    ((P.weight_test y).mul (hf.comp measurable_prodMk_left)).integrable _
  simp_rw [P.integral_draw]
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hr y,smul_eq_mul]
  exact P.posterior_mean ν y (fun σ => F (y,σ))

omit [MeasurableSingletonClass A] in
theorem Records.positive (hr : P.Records ν ρ) (y : Word A n) : 0 < ρ.real {y} :=
  (P.mass_pos ν y).trans_eq (hr y).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Sensor
end
