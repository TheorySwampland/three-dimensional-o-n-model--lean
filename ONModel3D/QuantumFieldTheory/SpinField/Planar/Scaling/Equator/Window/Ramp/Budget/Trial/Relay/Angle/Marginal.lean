module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle.Determinant
import Mathlib.Tactic.Linarith

/-! Averaging over the actual exterior gives the other normalization
of the channel. This uses only the update at the larger window and
rotation invariance of the smaller marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface

variable {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)} {C D : Finset Site}

theorem channel_average (h : Updates β D μ) (y : Pattern 2 C) :
    (∫ σ, channel β μ D C σ y ∂μ.toMeasure) = 1 := by
  have hc : Continuous fun τ => conditionalDensity β C τ y :=
    (continuous_conditionalDensity 2 C).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  simp only [channel, LayerBridge.Exterior.ratio, integral_div, windowDensity_apply,
    ← h.integral (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  exact div_self (windowDensity_pos β μ y).ne'

theorem Invariant.channel_average_rotate (hi : Invariant β μ C) (h : Updates β D μ)
    (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (y : Pattern 2 C) :
    (∫ σ, channel β μ D C (rotateConfig U σ) y ∂μ.toMeasure) = 1 := by
  obtain ⟨x, rfl⟩ := (rotatePattern U C).surjective y
  simp only [hi.channel_rotate, channel_average h]

theorem Invariant.ground_average_rotate (hi : Invariant β μ C) (h : Updates β D μ)
    (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (y : Pattern 2 C) :
    (∫ σ, ground β μ D C (rotateConfig U σ) y ∂μ.toMeasure) = 1 := by
  let f (σ : SpinConfiguration 2) (z : Circle) :=
    channel β μ D C (turn z (rotateConfig U σ)) y
  have hc : Continuous f.uncurry := (LayerBridge.Exterior.continuous_ratio β D C μ).comp
    ((continuous_turn.comp (continuous_snd.prodMk ((rotateConfig U).continuous.comp
      continuous_fst))).prodMk continuous_const)
  simp_rw [ground_eq]
  change (∫ σ, ∫ z, f σ z ∂XY.uniform ∂μ.toMeasure) = _
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  have he (z : Circle) : (∫ σ, f σ z ∂μ.toMeasure) = 1 := by
    simp only [f, turn_rotate]
    exact hi.channel_average_rotate h (U.trans (XY.spinMul z)) y
  simp only [he, integral_const, probReal_univ, one_smul]

theorem Invariant.ground_average (hi : Invariant β μ C) (h : Updates β D μ) (y : Pattern 2 C) :
    (∫ σ, ground β μ D C σ y ∂μ.toMeasure) = 1 :=
  hi.ground_average_rotate h (LinearIsometryEquiv.refl ℝ (SpinSpace 2)) y

theorem Invariant.fraction_average (hi : Invariant β μ C) (h : Updates β D μ) :
    (∫ σ, fraction β μ D C σ ∂μ.toMeasure) = 1 / peak β μ D C := by
  simp only [fraction, integral_div, hi.ground_average h]

private theorem mean_dominates {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    (ρ : Measure Z) [IsFiniteMeasure ρ] (f g u : Z → ℝ) (a b : ℝ)
    (hf : Continuous f) (hg : Continuous g) (hu : Continuous u)
    (h₁ : (∫ σ, f σ ∂ρ) = 1) (h₂ : (∫ σ, g σ ∂ρ) = 1)
    (h₃ : (∫ σ, u σ ∂ρ) = 1 / b) (hb : 0 < b)
    (h : ∀ σ, 0 ≤ f σ + g σ - 2 * a * u σ) : a ≤ b := by
  have hF := hf.integrable_of_hasCompactSupport (μ := ρ) (.of_compactSpace _)
  have hG := hg.integrable_of_hasCompactSupport (μ := ρ) (.of_compactSpace _)
  have hU := hu.integrable_of_hasCompactSupport (μ := ρ) (.of_compactSpace _)
  have hn := integral_mono (hU.const_mul (2 * a)) (hF.add hG) (fun σ => sub_nonneg.mp (h σ))
  simp only [Pi.add_apply] at hn
  rw [integral_const_mul, integral_add hF hG, h₁, h₂, h₃, ← mul_div_assoc, mul_one] at hn
  linarith only [(div_le_iff₀ hb).mp hn]

theorem ground_le_peak (hβ : 0 ≤ β) (hi : Invariant β μ C) (hu : Updates β D μ)
    (h : C ⊆ D) (ht : 0 < harmonic β μ D C 1) (y : Pattern 2 C) :
    ground β μ D C XY.aligned y ≤ peak β μ D C := by
  have hc : Continuous fun σ => ground β μ D C σ y :=
    continuous_curry y ((joint_ground β μ D C).comp continuous_swap)
  exact mean_dominates μ.toMeasure (fun σ => ground β μ D C σ y)
    (fun σ => ground β μ D C (rotateConfig XY.spinConjugation σ) y)
    (fraction β μ D C) (ground β μ D C XY.aligned y) (peak β μ D C) hc (hc.comp (rotateConfig XY.spinConjugation).continuous)
    (continuous_fraction β μ D C) (hi.ground_average hu y)
    (hi.ground_average_rotate hu XY.spinConjugation y) (hi.fraction_average hu)
    (peak_pos _ _ _ _) (fun σ => (determinant hβ hi h ht σ y).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle
end
