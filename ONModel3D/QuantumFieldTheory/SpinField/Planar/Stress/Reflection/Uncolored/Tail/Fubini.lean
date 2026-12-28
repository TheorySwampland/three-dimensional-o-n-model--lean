module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Tail.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Average
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Resampling the unrevealed coordinates

Replacing the amplitudes on a fixed subset preserves the product prior.
The analogous sign sum counts every assignment equally often, with
multiplicity equal to the size of the unused sign table.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored.Tail

open Critical.AxialComparison MeasureTheory Filter
open scoped unitInterval

variable {V : Type} [DecidableEq V] (M : Finset V)

theorem continuous_put_pair : Continuous (fun p : (V → I) × (V → I) => put M p.1 p.2) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ M
  · simp only [put, ite_eq_left hi]
    exact (continuous_apply i).comp continuous_snd
  · simp only [put, ite_eq_right hi]
    exact (continuous_apply i).comp continuous_fst

variable [Fintype V]

theorem put_preserving (μ : Measure I) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun p : (V → I) × (V → I) => put M p.1 p.2)
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) (Measure.pi fun _ => μ) := by
  let f (i : V) (q : I × I) := if i ∈ M then q.2 else q.1
  have hf (i) : MeasurePreserving (f i) (μ.prod μ) μ := by
    by_cases hi : i ∈ M
    · simp only [f, ite_eq_left hi]
      exact measurePreserving_snd
    · simp only [f, ite_eq_right hi]
      exact measurePreserving_fst
  have hp := measurePreserving_pi (fun _ => μ.prod μ) (fun _ => μ) hf
  exact hp.comp ((measurePreserving_arrowProdEquivProdArrow I I V
    (fun _ => μ) (fun _ => μ)).symm _)

theorem integral_put_amplitude (μ : Measure I) [IsProbabilityMeasure μ]
    {F : (V → I) → ℝ} (hf : Continuous F) :
    (∫ b, ∫ u, F (put M b u) ∂Measure.pi fun _ => μ ∂Measure.pi fun _ => μ) =
      ∫ u, F u ∂Measure.pi fun _ => μ := by
  have hp := put_preserving M μ
  have hi : Integrable (fun p : (V → I) × (V → I) => F (put M p.1 p.2))
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) :=
    (hf.comp (continuous_put_pair M)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_prod _ hi, ← integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable,
    hp.map_eq]

theorem sum_signPut (F : (V → Bool) → ℝ) :
    (∑ τ, ∑ c, F (signPut M τ c)) = (Fintype.card (V → Bool) : ℝ) * ∑ c, F c := by
  rw [Finset.sum_comm]
  exact merge_sum M F

theorem integral_put (g : (V → I) → (V → Bool) → ℝ)
    (hc : ∀ τ, Continuous (fun u => g u τ)) :
    (∫ b, ∑ τ, ∫ u, ∑ c, g (put M b u) (signPut M τ c)
        ∂Measure.pi fun _ => amplitudePrior ∂Measure.pi fun _ => amplitudePrior) =
      (Fintype.card (V → Bool) : ℝ) * ∫ u, ∑ c, g u c ∂Measure.pi fun _ => amplitudePrior := by
  have hi (b τ) : Integrable (fun u => ∑ c, g (put M b u) (signPut M τ c))
      (Measure.pi fun _ => amplitudePrior) :=
    (continuous_finsetSum _ fun c _ =>
      (hc _).comp (continuous_put M b)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (b) : (∑ τ, ∫ u, ∑ c, g (put M b u) (signPut M τ c)
        ∂Measure.pi fun _ => amplitudePrior) =
      (Fintype.card (V → Bool) : ℝ) *
        ∫ u, ∑ c, g (put M b u) c ∂Measure.pi fun _ => amplitudePrior := by
    rw [← integral_finsetSum _ (fun τ _ => hi b τ), ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun u => sum_signPut M (g (put M b u)))
  simp only [he, integral_const_mul]
  exact congrArg ((Fintype.card (V → Bool) : ℝ) * ·)
    (integral_put_amplitude M amplitudePrior (continuous_finsetSum _ fun c _ => hc c))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored.Tail
end
