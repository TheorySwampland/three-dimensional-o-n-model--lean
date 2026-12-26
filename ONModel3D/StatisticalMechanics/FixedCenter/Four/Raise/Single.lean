module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise.Stage
import Mathlib.Tactic

/-! One planar increase costs at most the transverse inverse Jacobian.
The zero-radius ambiguity is confined to the null boundary of the ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise

open MeasureTheory PhaseDiagram LeeYang
open QuantumFieldTheory.SpinField.Critical.Charge
open Moderate.Coupling (Distinct)
open scoped ENNReal

variable {N : ℕ+} {a b c d : Fin N}

variable {u : ℝ}

private theorem lintegral_join (hab : a ≠ b) {f : Spin N → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ s, f s ∂sphereLaw N) =
      ∫⁻ z, ∫⁻ θ, f (joinSpin hab (z, θ)) ∂XY.uniform ∂discLaw a b :=
  ((joinSpin_preserving hab).lintegral_comp hf).symm.trans
    (lintegral_prod _ (hf.comp (continuous_joinSpin hab).measurable).aemeasurable)

theorem lintegral_contract (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1)
    {F : Disc a b → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F (contract hu z) ∂discLaw a b) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (N : ℕ)) * ∫⁻ z, F z ∂discLaw a b := by
  rw [← lintegral_map hF (continuous_contract hu).measurable]
  exact (lintegral_mono' (map_contract_le a b hu) (le_refl F)).trans_eq
    (lintegral_smul_measure _ _)

theorem lintegral_stage (hab : a ≠ b) (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1)
    {f : Spin N → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ s, f (stage hab hu s) ∂sphereLaw N) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (N : ℕ)) * ∫⁻ s, f s ∂sphereLaw N := by
  have hc : Measurable fun s => f (stage hab hu s) := hf.comp (measurable_stage hab hu)
  rw [lintegral_join hab hc, lintegral_join hab hf]
  let F (z : Disc a b) := ∫⁻ θ, f (joinSpin hab (z, θ)) ∂XY.uniform
  have hF : Measurable F := (hf.comp (continuous_joinSpin hab).measurable).lintegral_prod_right'
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (lintegral_contract hu hF)
  filter_upwards [ae_discRadius_pos a b] with z hz
  exact lintegral_congr fun θ => congrArg f (stage_joinSpin hab hu hz θ)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise
end
