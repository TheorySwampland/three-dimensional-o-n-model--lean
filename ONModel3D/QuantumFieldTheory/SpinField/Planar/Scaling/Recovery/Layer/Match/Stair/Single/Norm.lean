module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Read

/-! A common bound on the mean squares of the coordinates controls
the mean square of the supremum norm, also for an empty index set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair.Single

open MeasureTheory StatisticalMechanics Critical Filter
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
local notation "Ω" => SpinConfiguration 2


theorem integral_le {π : State} {I : Type} [Fintype I] {F : Ω → I → ℝ} {ξ : ℝ}
    (h : Continuous F) (hh : ∀ i, (∫ σ, F σ i ^ 2 ∂π.toMeasure) ≤ ξ) :
    (∫ σ, ‖F σ‖^2 ∂π.toMeasure) ≤ Fintype.card I * ξ := by
  have hi (i : I) (_ : i ∈ Finset.univ) :
      Integrable (fun σ => F σ i ^ 2) π.toMeasure :=
    (((continuous_apply i).comp h).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (integrable_finsetSum _ hi) (.of_forall fun σ => ?_)).trans ?_
  · have hp := Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (F σ i))
    apply (Real.le_sqrt (norm_nonneg _) hp).mp
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    apply (Real.le_sqrt (norm_nonneg _) hp).mpr
    rw [Real.norm_eq_abs,sq_abs]
    exact Finset.single_le_sum (f := fun j => (F σ j)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  rw [integral_finsetSum _ hi]
  exact (Finset.sum_le_card_nsmul _ _ ξ (fun i _ => hh i)).trans_eq
    (by rw [Finset.card_univ,nsmul_eq_mul])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair.Single
