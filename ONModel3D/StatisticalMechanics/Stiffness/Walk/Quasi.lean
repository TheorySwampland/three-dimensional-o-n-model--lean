module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Turn
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Tilt
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Disintegrate
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The law of the environment is quasi-invariant under the rotation of one spin
inside the quadrant. The density is the ratio of the partition functions of
both colours, continuity/scalar-variance/field.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory
open Color
open Mark (Axes)
open Local (p_swirl q_swirl)
open Directional (adjacent)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open scoped InnerProductSpace ENNReal

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {x : Site}
  {t : ℝ}

/-- The exponent of the change of variables under a rotation at one site. -/
def twistWeight (β : ℝ) (E : Axes N) (x : Site) (t : ℝ) (σ : SpinConfiguration N) : ℝ :=
  β * ∑ y ∈ adjacent x, ⟪(swirl E (-t) (σ x)).val - (σ x).val, (σ y).val⟫_ℝ

/-- A Gibbs state is quasi-invariant under the rotation of one spin. -/
theorem lintegral_swirlAt (hg : IsGibbsState β ν) (E : Axes N) (x : Site) (t : ℝ)
    {K : SpinConfiguration N → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ σ, K (swirlAt E x t σ) ∂ν.toMeasure =
      ∫⁻ σ, K σ * ENNReal.ofReal (Real.exp (twistWeight β E x t σ)) ∂ν.toMeasure := by
  let U (y : Site) : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N :=
    if y = x then turn E (-t) else LinearIsometryEquiv.refl ℝ _
  let W (σ : SpinConfiguration N) : ℝ :=
    Real.exp (β * (PhaseDiagram.Pressure.energy N (incidentBonds {x}) (swirlAt E x (-t) σ) -
      PhaseDiagram.Pressure.energy N (incidentBonds {x}) σ))
  have hU : ∀ y ∉ ({x} : Finset Site), U y = LinearIsometryEquiv.refl ℝ _ := fun y hy =>
    ite_eq_right (by simpa using hy)
  have hs : Continuous fun σ : SpinConfiguration N => swirlAt E x (-t) σ := by
    have h1 : Continuous fun η : SpinConfiguration N => ((-t, η) : ℝ × SpinConfiguration N) :=
      continuous_const.prodMk continuous_id
    have h2 := (continuous_swirlAt E x).comp h1
    exact h2
  have hW : Continuous W := by
    have h0 := (PhaseDiagram.Pressure.energy N (incidentBonds {x})).continuous
    exact (continuous_const.mul ((h0.comp hs).sub h0)).rexp
  have hWe (σ : SpinConfiguration N) : W σ = Real.exp (twistWeight β E x t σ) := by
    dsimp only [W, twistWeight]
    rw [energy_site, energy_site, ← Finset.sum_sub_distrib]
    congr 2
    refine Finset.sum_congr rfl fun y hy => ?_
    have hn : y ≠ x := by
      rintro rfl
      exact Directional.not_adjacent _ hy
    rw [swirlAt_self, swirlAt_of_ne hn, inner_sub_left]
  let μ := ν.toMeasure.withDensity fun σ => ENNReal.ofReal (W σ)
  have hWi : Integrable W ν.toMeasure := integrable_spin hW
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hWi.2
  have he : μ.map (fun σ => swirlAt E x (-t) σ) = ν.toMeasure := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun G => ?_
    have h1 := PhaseDiagram.Infrared.integral_twist hg {x} U hU G G.continuous
    have h2 (σ : SpinConfiguration N) : PhaseDiagram.Infrared.twist U σ = swirlAt E x (-t) σ :=
      twist_turn E x (-t) σ
    simp only [h2] at h1
    rw [integral_map hs.aemeasurable G.continuous.aestronglyMeasurable, ← h1,
      integral_withDensity_eq_integral_toReal_smul hW.measurable.ennreal_ofReal
        (.of_forall fun σ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
  have hKs : Measurable fun σ => K (swirlAt E x t σ) := hK.comp (measurable_swirlAt E x t)
  calc ∫⁻ σ, K (swirlAt E x t σ) ∂ν.toMeasure
      = ∫⁻ σ, K (swirlAt E x t σ) ∂μ.map (fun σ => swirlAt E x (-t) σ) := by rw [he]
    _ = ∫⁻ σ, K σ ∂μ := by
      rw [lintegral_map hKs (measurable_swirlAt E x (-t))]
      simp only [swirlAt_neg']
    _ = _ := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hW.measurable.ennreal_ofReal hK]
      refine lintegral_congr fun σ => ?_
      rw [Pi.mul_apply, hWe, mul_comm]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
