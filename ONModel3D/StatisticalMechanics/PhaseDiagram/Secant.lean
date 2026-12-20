module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Finite-volume pressure secants with arbitrary unit exterior data.
The inequalities hold uniformly over both choices of the exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Pressure

variable {N : ℕ+} {β γ : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

def Z (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) : ℝ :=
  ∫ η, weight β Λ (fun x => (σ x).val) η ∂reference N Λ

theorem Z_pos (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) : 0 < Z β Λ σ :=
  partition_pos _ _ _

theorem weight_energy (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) (η : Pattern N Λ) :
    weight β Λ (fun x => (σ x).val) η =
      Real.exp (β * energy N (incidentBonds Λ) (fillRegion Λ σ η)) := by
  rw [weight_fill,energy_apply]
  rfl

theorem tilt_partition (β γ : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) :
    (∫ τ, Real.exp ((γ-β) * energy N (incidentBonds Λ) τ) ∂(updateLaw β Λ σ).toMeasure) =
      Z γ Λ σ / Z β Λ σ := by
  let E := energy N (incidentBonds Λ)
  let F : C(SpinConfiguration N,ℝ) :=
    ⟨fun τ => Real.exp ((γ-β) * E τ),(continuous_const.mul E.continuous).rexp⟩
  change (∫ τ, F τ ∂(updateLaw β Λ σ).toMeasure) = _
  rw [integral_updateLaw,resample,finiteExpectation]
  dsimp only
  apply congrArg (· / Z β Λ σ)
  apply integral_congr_ae
  filter_upwards with η
  change Real.exp ((γ-β) * E (fillRegion Λ σ η)) * _ = _
  rw [weight_energy,weight_energy,← Real.exp_add,← add_mul,sub_add_cancel]

theorem secant (β γ : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) :
    (γ-β) * readings (updateLaw β Λ σ) (energy N (incidentBonds Λ)) ≤
      Real.log (Z γ Λ σ) - Real.log (Z β Λ σ) := by
  let f := fun τ => (γ-β) * energy N (incidentBonds Λ) τ
  have hc : Continuous f := continuous_const.mul (energy N (incidentBonds Λ)).continuous
  have h := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (μ := (updateLaw β Λ σ).toMeasure) (f := f) (Eventually.of_forall fun _ => Set.mem_univ _)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hc.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  unfold f at h
  rw [integral_const_mul,tilt_partition] at h
  have hp := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp,Real.log_div (Z_pos _ _ _).ne' (Z_pos _ _ _).ne'] at hp
  exact hp

theorem log_boundary (β : ℝ) (r : ℕ) (σ τ : SpinConfiguration N) :
    Real.log (Z β (box (r+1)) σ) ≤ Real.log (Z β (box (r+1)) τ) +
      |β| * (2 * ((shell r).card : ℝ)) := by
  let Λ := box (r+1)
  let C := |β| * (2 * ((shell r).card : ℝ))
  have hw (η : Pattern N Λ) : weight β Λ (fun x => (σ x).val) η ≤
      weight β Λ (fun x => (τ x).val) η * Real.exp C := by
    rw [weight_energy,weight_energy,← Real.exp_add,Real.exp_le_exp,← sub_le_iff_le_add',← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,energy_split,energy_split,energy_core_eq r σ τ η,add_sub_add_right_eq_sub]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (abs_energy_le _ _) (abs_energy_le _ _))
  have hz : Z β Λ σ ≤ Z β Λ τ * Real.exp C := by
    unfold Z
    rw [← integral_mul_const]
    exact integral_mono (integrable_weight _ _ _) ((integrable_weight _ _ _).mul_const _) hw
  have hl := Real.log_le_log (Z_pos _ _ _) hz
  rw [Real.log_mul (Z_pos _ _ _).ne' (Real.exp_pos _).ne',Real.log_exp] at hl
  exact hl

theorem compare_exteriors (β γ : ℝ) (r : ℕ) (σ τ : SpinConfiguration N) :
    let Λ := box (r+1)
    let E := energy N (incidentBonds Λ)
    (γ-β) * readings (updateLaw β Λ σ) E ≤
      (γ-β) * readings (updateLaw γ Λ τ) E +
        (|β|+|γ|) * (2 * ((shell r).card : ℝ)) := by
  intro Λ E
  unfold E Λ
  linarith only [secant β γ (box (r+1)) σ,secant γ β (box (r+1)) τ,
    log_boundary γ r σ τ,log_boundary β r τ σ]

end Pressure

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
