module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.WeakGrid

/-! # Varying block radii in the weak displacement limit

The covariance changes with the size of the pinned box. Apply the weighted
compactness argument to the entire sequence of kernels and carry the
nonnegativity of each row to the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance

open Critical Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase OrderedPhase.Rotation
open scoped Topology

open OrderedPhase.Spectral (weightVolume volume_ac_weightVolume exists_weak_density
  ae_le_of_weak_limit ae_ge_of_weak_limit)

theorem row_limit {B : ℝ} (K : ℕ → Site → ℝ)
    (hK : ∀ n x, |K n x| ≤ B / (1 + dist x 0)) (hp : ∀ n x, 0 ≤ K n x)
    (R : ℕ → Scale) :
    ∃ (k : ℕ → ℕ) (C : Point 2 → ℝ), StrictMono k ∧ AEStronglyMeasurable C volume ∧
      (∀ᵐ z ∂volume, 0 ≤ C z ∧ ‖C z‖ ≤ B / ‖z‖) ∧
      ∀ F : Point 2 → ℝ, Continuous F → HasCompactSupport F →
        Tendsto (fun j => ∫ z, gridKernel (K (k j)) (R (k j)) z * F z) atTop (𝓝 (∫ z, C z * F z)) := by
  let v (n : ℕ) (z : Point 2) : ℝ := ‖z‖ * gridKernel (K n) (R n) z
  have hm (n) : AEStronglyMeasurable (v n) weightVolume :=
    (continuous_norm.measurable.mul (measurable_gridKernel (K n) (R n))).aestronglyMeasurable
  have hb (n) : ∀ᵐ z ∂weightVolume, ‖v n z‖ ≤ B :=
    Eventually.of_forall (weighted_grid_bound (hK n) (R n))
  obtain ⟨k,u,hk,hu,hw⟩ := exists_weak_density B hm hb
  refine ⟨k,fun z => u z / ‖z‖,hk,(hu.aestronglyMeasurable.mono_ac volume_ac_weightVolume).div₀
    continuous_norm.aestronglyMeasurable,?_,?_⟩
  · have h₁ : (fun _ => (0 : ℝ)) ≤ᵐ[weightVolume] u :=
      ae_le_of_weak_limit (l := fun _ _ => (0 : ℝ)) (fun j => hm (k j)) (fun j => hb (k j))
        hu hw (integrable_const _) (Eventually.of_forall fun _ => tendsto_const_nhds)
        (Eventually.of_forall fun z => Eventually.of_forall fun j =>
          mul_nonneg (norm_nonneg _) (mul_nonneg (R (k j)).property.le (hp _ _)))
    have h₂ : u ≤ᵐ[weightVolume] fun _ => B :=
      ae_ge_of_weak_limit (l := fun _ _ => B) (fun j => hm (k j)) (fun j => hb (k j))
        hu hw (integrable_const _) (Eventually.of_forall fun _ => tendsto_const_nhds)
        (Eventually.of_forall fun z => Eventually.of_forall fun j =>
          le_of_abs_le (weighted_grid_bound (hK (k j)) (R (k j)) z))
    apply volume_ac_weightVolume.ae_le
    filter_upwards [h₁,h₂] with z hl hh
    refine ⟨div_nonneg hl (norm_nonneg _), ?_⟩
    rw [norm_div,Real.norm_of_nonneg (norm_nonneg _),Real.norm_eq_abs]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨(neg_nonpos.mpr (hl.trans hh)).trans hl,hh⟩) (norm_nonneg _)
  · intro F hF hc
    have hct : Continuous (displacementTest F) := by unfold displacementTest; fun_prop
    have hco : HasCompactSupport (displacementTest F) :=
      hc.mul_left (f := fun z => ‖z‖ * (1 + ‖z‖)^2)
    have ht := hw _ (hct.memLp_of_hasCompactSupport hco)
    simp only [integral_displacementTest] at ht
    refine ht.congr fun j => integral_congr_ae ?_
    filter_upwards [Critical.ae_frequency_pos] with z hz
    rw [show v (k j) z = ‖z‖ * gridKernel (K (k j)) (R (k j)) z from rfl,
      mul_div_cancel_left₀ _ hz.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance
end
