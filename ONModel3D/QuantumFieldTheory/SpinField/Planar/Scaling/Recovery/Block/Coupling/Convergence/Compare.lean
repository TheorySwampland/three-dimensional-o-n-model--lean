module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Coupling.Convergence.Record

/-! The prediction on a fixed row is identical when the rows agree.
Unmatched rows cost only their probability. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Coupling.Convergence

open Critical Filter MeasureTheory QFTInfra.Foundation
open Cell (read Row)
open Strong.Record (mean mean_mem)
open scoped Topology

variable {μ : FieldLaw 2} {b : ℕ → Cut} {Y : Field 2 → ℝ}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {F G : Ξ → Field 2}

theorem compare (μ : FieldLaw 2) (b : ℕ → Cut)
    (hF : Measurable F) (hG : Measurable G) (hy : Measurable Y)
    (hY : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) (j : ℕ) :
    (∫ ξ, |Y (F ξ) - Y (G ξ)| ∂ρ) ≤
      (∫ ξ, error μ b Y j (F ξ) ∂ρ) + ρ.real {ξ | read b j (G ξ) ≠ read b j (F ξ)} +
        ∫ ξ, error μ b Y j (G ξ) ∂ρ := by
  let E := {ξ | read b j (G ξ) ≠ read b j (F ξ)}
  have he : MeasurableSet E :=
    (measurableSet_eq_fun ((Cell.measurable_read b j).comp hG)
      ((Cell.measurable_read b j).comp hF)).compl
  have hm : Integrable (E.indicator (fun _ => (1:ℝ))) ρ := (integrable_const _).indicator he
  have h₁ : Integrable (fun ξ => error μ b Y j (F ξ)) ρ :=
    Integrable.of_bound ((measurable_error μ b hy j).comp hF).aestronglyMeasurable 1
      (.of_forall fun _ => error_bound μ b hY j _)
  have h₂ : Integrable (fun ξ => error μ b Y j (G ξ)) ρ :=
    Integrable.of_bound ((measurable_error μ b hy j).comp hG).aestronglyMeasurable 1
      (.of_forall fun _ => error_bound μ b hY j _)
  have h₀ : ρ.real E = ∫ ξ, E.indicator (fun _ => (1:ℝ)) ξ ∂ρ := (integral_indicator_one he).symm
  rw [h₀,← integral_add' h₁ hm,← integral_add' (h₁.add hm) h₂]
  refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((h₁.add hm).add h₂) ?_
  refine .of_forall fun ξ => ?_
  simp only [Pi.add_apply]
  by_cases hx : ξ ∈ E
  · rw [Set.indicator_of_mem hx]
    exact (unit_difference (hY _) (hY _)).trans
      (le_trans (le_add_of_nonneg_left (abs_nonneg _)) (le_add_of_nonneg_right (abs_nonneg _)))
  have hs : read b j (G ξ) = read b j (F ξ) := not_ne_iff.mp hx
  rw [Set.indicator_of_notMem hx,add_zero,error,error,hs,abs_sub_comm (Y (G ξ))]
  exact abs_sub_le _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Coupling.Convergence
