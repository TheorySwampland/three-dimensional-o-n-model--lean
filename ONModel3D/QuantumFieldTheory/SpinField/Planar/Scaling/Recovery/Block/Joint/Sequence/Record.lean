module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! # Conditioning on a finite magnetic record

The atom integral formula is a version of conditional expectation.
No assumption on the masses of the atoms is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint

open MeasureTheory Filter
open Cell (read mean)
local notation "Ω" => SpinConfiguration 2

theorem mean_ae (ν : ProbabilityMeasure Ω) (b : ℕ → Cut) (j : ℕ)
    {F : Ω → Field 2} {X : Ω → ℝ} (hF : Measurable F)
    (hX : Measurable X) (hx : ∀ σ, X σ ∈ Set.Icc (0:ℝ) 1) :
    (fun σ => mean ν b j F X (read b j (F σ))) =ᵐ[ν.toMeasure]
      ν.toMeasure[X | MeasurableSpace.comap (fun σ => read b j (F σ)) inferInstance] := by
  let R (σ : Ω) := read b j (F σ)
  have hr : Measurable R := (Cell.measurable_read b j).comp hF
  have hi : Integrable X ν.toMeasure :=
    Integrable.of_bound hX.aestronglyMeasurable 1
      (.of_forall fun σ => (Real.norm_of_nonneg (hx σ).1).trans_le (hx σ).2)
  have ht := Cell.integrable_row ν b j hF (mean ν b j F X)
  have hm : Measurable[MeasurableSpace.comap R inferInstance]
      (fun σ => mean ν b j F X (read b j (F σ))) :=
    (measurable_of_finite (mean ν b j F X)).comp (comap_measurable R)
  refine ae_eq_condExp_of_forall_setIntegral_eq hr.comap_le hi
    (fun _ _ _ => ht.integrableOn) ?_ hm.stronglyMeasurable.aestronglyMeasurable
  rintro _ ⟨E,hE,rfl⟩ _
  have he : (∫ σ in R ⁻¹' E, residual ν b j F X σ ∂ν.toMeasure) = 0 := by
    rw [← integral_indicator (hr hE),← Cell.integral_mul ν b j hF hX hx
      (E.indicator (fun _ => (1:ℝ)))]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    by_cases hs : read b j (F σ) ∈ E <;> simp [Set.indicator,R,hs]
  simp_rw [Cell.residual_eq] at he
  rw [integral_sub hi.integrableOn ht.integrableOn] at he
  exact (sub_eq_zero.mp he).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint
end
