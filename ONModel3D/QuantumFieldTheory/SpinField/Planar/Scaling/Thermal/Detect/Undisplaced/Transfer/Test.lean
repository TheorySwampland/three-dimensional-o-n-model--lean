module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Wall
import ONModel3D.StatisticalMechanics.GibbsLimit
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Readings on a wall and the comparison of posterior scores, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

open Stress Stress.Fixed Stress.Fixed.Construction

section

variable {β : ℝ}

open StatisticalMechanics NonGaussian MeasureTheory ProbabilityTheory Filter

variable {r : ℕ} {d X : Observable}

variable (β) in
/-- A single strict interior update fixes the law. It need not be a
Gibbs state for other regions. -/
abbrev PreservesWall (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) : Prop :=
  wallKernel β r ∘ₘ ν.toMeasure = ν.toMeasure

variable (β) in
def wallReading (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable) (r : ℕ) : ℝ :=
  ∫ σ, |gibbsAverage β (box (r - 1)) X σ| ∂ν.toMeasure

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem preservesWall_state (hν : Row β ν) (r : ℕ) : PreservesWall β ν r :=
  (gibbs_iff_specification β ν).mp hν.gibbs _

theorem PreservesWall.integral (hw : PreservesWall β ν r) (hi : Integrable X ν.toMeasure) :
    (∫ σ, X σ ∂ν.toMeasure) = ∫ σ, gibbsAverage β (box (r - 1)) X σ ∂ν.toMeasure := by
  have hk : Integrable X (wallKernel β r ∘ₘ ν.toMeasure) := by rwa [hw]
  have he := integral_specification β (box (r - 1)) ν hk
  rw [hw] at he
  exact he

theorem PreservesWall.integrable (hw : PreservesWall β ν r) (hi : Integrable X ν.toMeasure) :
    Integrable (gibbsAverage β (box (r - 1)) X) ν.toMeasure := by
  have hk : Integrable X (wallKernel β r ∘ₘ ν.toMeasure) := by rwa [hw]
  rw [Measure.comp_eq_comp_const_apply] at hk
  exact hk.integral_comp

theorem WallTest.resample (hd : WallTest r d) (hw : PreservesWall β ν r) (hX : Measurable X)
    (hi : Integrable X ν.toMeasure) :
    (∫ σ, X σ * d σ ∂ν.toMeasure) =
      ∫ σ, gibbsAverage β (box (r - 1)) X σ * d σ ∂ν.toMeasure := by
  have hh : Integrable (fun σ => X σ * d σ) ν.toMeasure :=
    hi.mul_bdd hd.measurable.aestronglyMeasurable (c := 1)
      (.of_forall fun σ => by rw [Real.norm_eq_abs]; exact hd.unit σ)
  rw [hw.integral hh]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change gibbsAverage β (box (r - 1)) (fun τ => X τ * d τ) σ = _
  have hY : Measurable (fun τ => X τ * d τ) := hX.mul hd.measurable
  simp only [gibbsAverage_finite hX, gibbsAverage_finite hY,
    ← integral_patternLaw, WallGate.wall_fill hd.support, integral_mul_const]

theorem PreservesWall.test (hw : PreservesWall β ν r) (hr : 0 < r) (hX : Measurable X)
    (hi : Integrable X ν.toMeasure) (hs : DependsOn X (box r : Set Site)) :
    ∃ d : Observable, WallTest r d ∧ wallReading β ν X r =
      ∫ σ, X σ * d σ ∂ν.toMeasure := by
  let Y := gibbsAverage β (box (r - 1)) X
  let d : Observable := fun σ => if 0 ≤ Y σ then 1 else -1
  have hm : Measurable Y :=
    (StronglyMeasurable.integral_kernel (κ := wallKernel β r) hX.stronglyMeasurable).measurable
  have hd : WallTest r d := by
    refine ⟨Measurable.ite (measurableSet_le measurable_const hm)
      measurable_const measurable_const, ?_, ?_⟩
    · intro σ τ he
      have hw : Y σ = Y τ := wall_dependsOn hr hX hs he
      simp only [d, hw]
    intro σ
    unfold d
    split <;> simp
  refine ⟨d, hd, ?_⟩
  rw [(WallTest.resample hd) hw hX hi, wallReading]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change |Y σ| = Y σ * d σ
  unfold d
  split
  · rw [abs_of_nonneg (by assumption), mul_one]
  rw [abs_of_neg (lt_of_not_ge (by assumption)), mul_neg_one]

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Posterior

section

variable {β : ℝ}

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics ProbabilityTheory

variable {I : Type} [Fintype I] {Λ : Finset Site}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : I × Fin 2 → Observable}
    {V : I → Axis → Fin 2 → Observable} {i : I} {b : Axis}

local notation "Noise" => (I × Fin 2 → ℝ)

/-- Updating the same region a second time leaves the conditional prior unchanged. -/
theorem update_stable_ae (Λ : Finset Site) (σ : SpinConfiguration 2) :
    ∀ᵐ τ ∂(updateLaw β Λ σ).toMeasure,
      updateLaw β Λ τ = updateLaw β Λ σ := by
  let H := fillRegion Λ σ
  have hc : Continuous H := continuous_fill Λ σ
  have hp : ∀ᵐ τ ∂(updateLaw β Λ σ).toMeasure, τ ∈ Set.range H := by
    rw [updateLaw, volumeLaw, ProbabilityMeasure.toMeasure_map]
    exact ae_map_mem_range (isCompact_range hc).measurableSet hc.measurable.aemeasurable
  filter_upwards [hp] with τ hτ
  obtain ⟨η, rfl⟩ := hτ
  refine ext_of_observe fun A F => ?_
  rw [integral_updateLaw, integral_updateLaw]
  exact resample_fill β Λ (observe F) σ η

variable (β) in
def wallScore (Λ : Finset Site) (S : I × Fin 2 → Observable)
    (V : I → Axis → Fin 2 → Observable) (i : I) (b : Axis) : Observable :=
  fun σ => noiseScore (updateLaw β Λ σ) S V i b σ

theorem wallScore_zero (hS : ∀ u, Measurable (S u))
    (hV : ∀ k a j, Measurable (V k a j)) (σ : SpinConfiguration 2)
    (hi : ∀ j, Integrable (V i b j) (updateLaw β Λ σ).toMeasure) :
    Integrable (wallScore β Λ S V i b) (updateLaw β Λ σ).toMeasure ∧
    gibbsAverage β Λ (wallScore β Λ S V i b) σ = 0 := by
  have he : wallScore β Λ S V i b =ᵐ[(updateLaw β Λ σ).toMeasure]
      noiseScore (updateLaw β Λ σ) S V i b := by
    filter_upwards [update_stable_ae Λ σ] with τ hτ
    simp only [wallScore, hτ]
  obtain ⟨hj, h0⟩ := noiseScore_zero hS hV hi
  exact ⟨hj.congr he.symm, (integral_congr_ae he).trans h0⟩

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior
end
