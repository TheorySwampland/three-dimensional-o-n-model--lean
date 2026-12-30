module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Bridge.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Positive.Gram
import all ONModel3D.StatisticalMechanics.CenterPlane.Reflection
import MaximalCorrelation.Covariance
import Mathlib.Tactic.Ring

/-! Reflection positivity bounds the off-diagonal entry before the volume limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Bridge

open Filter MeasureTheory Set
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open CenterPlane
open UniqueCFT.Entropy
open Equator.Plane (Bit data layer block)
open Equator.Plane.Bridge (Config Row hit area observed_hit measurable_hit agree entry pair
  continuous_pair decompose)
open Stiffness.Markov (level lower upper given mirror reindex)
open scoped Topology

open Stiffness.Markov LayerBridge.Surface
open QFTInfra.LatticeMaximalCorrelation (sq_le_of_quadratic)

variable (β : ℝ) {s t : Finset Bit}

theorem sample_reflects (n : ℕ) : Reflects 0 (sample β n) :=
  CenterPlane.reflects_box 0 β n PhaseDiagram.XY.axis

theorem sample_positive (n : ℕ) : Positive 0 (sample β n) :=
  CenterPlane.positive_box 0 β n PhaseDiagram.XY.axis

variable {F : C(SpinConfiguration 2, ℝ)}

theorem quadratic (n : ℕ) (hd : DependsOn (⇑F) (lower 0 0)) :
    ∀ᵐ σ ∂(sample β n).toMeasure, ∀ t : ℝ,
      0 ≤ gram (sample β n) 0 (reflected 0 F) (reflected 0 F) σ +
        2 * t * (sample β n).toMeasure[⇑F | observed 2 (level 0 0)] σ + t ^ 2 := by
  have h₁ : DependsOn (⇑(1 : C(SpinConfiguration 2, ℝ))) {x : Site | 0 ≤ x 0} :=
    fun _ _ _ => rfl
  have he : gram (sample β n) 0 1 1 = fun _ => 1 := by
    rw [gram_one]
    exact condExp_const (observed_le 2 (plane 0)) (1 : ℝ)
  filter_upwards [conditional_gram (sample_reflects β n) (sample_positive β n) (Equator.Plane.Bridge.half hd) h₁,
    (sample_reflects β n).condExp_reflected F] with σ hg hσ
  intro t
  have hh := hg t
  rw [he, mul_one, gram_one, hσ] at hh
  exact hh

private theorem mean (n : ℕ) (F : C(SpinConfiguration 2, ℝ))
    (hd : DependsOn (⇑F) (lower 0 0))
    {E : Set (SpinConfiguration 2)} (he : MeasurableSet[observed 2 (level 0 0)] E) :
    (∫ σ in E, F σ ∂(sample β n).toMeasure) ^ 2 ≤
      (sample β n).toMeasure.real E *
      (∫ σ in E, F (reindex (mirror 0 0) σ) * F σ ∂(sample β n).toMeasure) := by
  let μ := (sample β n).toMeasure
  let A := reflected 0 F
  let H := μ[⇑F | observed 2 (level 0 0)]
  let B := gram (sample β n) 0 A A
  have hH : Integrable H (μ.restrict E) := integrable_condExp.integrableOn
  have hB : Integrable B (μ.restrict E) := integrable_condExp.integrableOn
  have h₁ : (∫ σ in E, H σ ∂μ) = ∫ σ in E, F σ ∂μ :=
    setIntegral_condExp (observed_le 2 _) (F.continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _)) he
  have h₂ : (∫ σ in E, B σ ∂μ) = ∫ σ in E, F (reindex (mirror 0 0) σ) * F σ ∂μ := by
    refine (setIntegral_condExp (observed_le 2 (plane 0))
      ((A * reflected 0 A).continuous.integrable_of_hasCompactSupport
        (.of_compactSpace _) (μ := μ)) he).trans ?_
    dsimp only [A]
    rw [reflected_reflected]
    rfl
  apply sq_le_of_quadratic
  intro t
  have hu : 0 ≤ ∫ σ in E, B σ + 2 * t * H σ + t ^ 2 ∂μ :=
    integral_nonneg_of_ae (ae_restrict_of_ae ((quadratic β n hd).mono fun _ h => h t))
  erw [integral_add (hB.add (hH.const_mul _)) (integrable_const _),
    integral_add hB (hH.const_mul _), integral_const_mul, setIntegral_const,
    smul_eq_mul, h₁, h₂] at hu
  refine hu.trans_eq ?_
  dsimp only [μ]
  ring

theorem positive (n : ℕ) {F : SpinConfiguration 2 → ℝ}
    (hc : Continuous F) (hd : DependsOn F (lower 0 0))
    {E : Set (SpinConfiguration 2)} (he : MeasurableSet[observed 2 (level 0 0)] E) :
    (∫ σ in E, F σ ∂(sample β n).toMeasure) ≤
      Real.sqrt ((sample β n).toMeasure.real E) *
      Real.sqrt (∫ σ in E, F (reindex (mirror 0 0) σ) * F σ ∂(sample β n).toMeasure) := by
  rw [← Real.sqrt_mul measureReal_nonneg]
  exact Real.le_sqrt_of_sq_le (mean β n ⟨F,hc⟩ hd he)

theorem reduction_lower {x y : Row s} {F : Config → ℝ}
    (hc : Continuous F) (hd : DependsOn F (lower 0 0)) (hw : Ratio β x y F)
    (n : ℕ) (h : Updates β (area s) (sample β n)) (ht : Disjoint s t) :
    (∫ σ in hit x, F σ ∂(sample β n).toMeasure) ≤
      reduction (data (sample β n)) s t x y := by
  rw [reduction_apply,decompose x t (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [entry,entry,hw h ht z]
  exact positive β n hc hd ((observed_hit x).inter (observed_hit z))

theorem lower_entry {x y : Row s} {F : Config → ℝ}
    (hc : Continuous F) (hd : DependsOn F (lower 0 0)) (hw : Ratio β x y F) :
    ∀ᶠ n in atTop, (∫ σ in hit x, F σ ∂(sample β n).toMeasure) ≤
      localState (data (sample β n)) s x y := by
  filter_upwards [sample_updates β s] with n hn
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_reduction_apply _ _ _) (.of_forall fun _ =>
      reduction_lower β hc hd hw n hn disjoint_sdiff_self_right)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Bridge
end
