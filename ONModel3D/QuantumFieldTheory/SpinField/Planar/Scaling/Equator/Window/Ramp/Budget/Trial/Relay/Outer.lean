module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Bound
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Norm
import Mathlib.Tactic.Linarith

/-! Averaging an auxiliary wall prediction on the actual parent wall.
The trial coefficient stays fixed, and its squared error is charged to the
conditional average of the full-window loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory StatisticalMechanics LayerBridge.Exterior LayerBridge.Surface
open FixedCenter.Large.Cylinder (sq_integral_mul_le)

variable {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)} {F A C D T : Finset Site}
    {a : ℝ} {g : SpinConfiguration 2 → Fin 2 → ℝ}

/-- The field on the auxiliary wall is averaged with the actual update
at the parent wall. -/
def average (β : ℝ) (T : Finset Site) (g : SpinConfiguration 2 → Fin 2 → ℝ)
    (σ : SpinConfiguration 2) (i : Fin 2) :=
  ∫ τ, g τ i ∂(updateLaw β T σ).toMeasure

def error (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) (D C : Finset Site)
    (g : SpinConfiguration 2 → Fin 2 → ℝ) (τ : SpinConfiguration 2) : ℝ :=
  loss (base μ C) (channel β μ D C τ) (model β μ D C (g τ))

def budget (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) (T D C : Finset Site)
    (g : SpinConfiguration 2 → Fin 2 → ℝ) (σ : SpinConfiguration 2) : ℝ :=
  ∫ τ, error β μ D C g τ ∂(updateLaw β T σ).toMeasure

theorem continuous_average (β : ℝ) (T : Finset Site)
    (hg : ∀ i, Continuous fun τ => g τ i) (i : Fin 2) :
    Continuous fun σ => average β T g σ i :=
  (ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,hg i⟩ : C(SpinConfiguration 2, ℝ))).comp (continuous_updateLaw 2 β T)

theorem average_bound (β : ℝ) (T : Finset Site) (hg : ∀ τ i, |g τ i| ≤ 1)
    (σ : SpinConfiguration 2) (i : Fin 2) : |average β T g σ i| ≤ 1 := by
  rw [average, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq (by simp)
  exact ae_of_all _ fun τ => (Real.norm_eq_abs _).trans_le (hg τ i)

theorem joint_model {Z : Type} [TopologicalSpace Z] (β : ℝ)
    (μ : ProbabilityMeasure (SpinConfiguration 2)) (D C : Finset Site)
    {v : Z → Fin 2 → ℝ} (hv : ∀ i, Continuous fun z => v z i) :
    Continuous (Function.uncurry fun z x => model β μ D C (v z) x) :=
  continuous_const.add (continuous_finsetSum _ fun i _ =>
    ((continuous_wire β μ D C i).comp continuous_snd).mul ((hv i).comp continuous_fst))

theorem continuous_error (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) (D C : Finset Site)
    (hg : ∀ i, Continuous fun τ => g τ i) : Continuous (error β μ D C g) := by
  let f (τ : SpinConfiguration 2) (x : Pattern 2 C) :=
    (Real.sqrt (channel β μ D C τ x) - Real.sqrt (model β μ D C (g τ) x)) ^ 2
  have hc : Continuous f.uncurry :=
    ((continuous_ratio β D C μ).sqrt.sub (joint_model β μ D C hg).sqrt).pow 2
  simpa only [Measure.restrict_univ] using!
    continuous_parametric_integral_of_continuous (μ := base μ C) hc isCompact_univ

theorem continuous_budget (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (T D C : Finset Site) (hg : ∀ i, Continuous fun τ => g τ i) :
    Continuous (budget β μ T D C g) :=
  (ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,continuous_error β μ D C hg⟩ : C(SpinConfiguration 2, ℝ))).comp
      (continuous_updateLaw 2 β T)

/-- The same trial coefficient and the same error budget survive the
second conditional average on the parent wall. -/
theorem outer_mean (hμ : ResamplesWindow β C μ) (hC : C ⊆ D) (hD : D ⊆ T)
    (hF : F ⊆ C) (hz : Centered μ F a) (hg : ∀ i, Continuous fun τ => g τ i)
    (hp : ∀ τ x, 0 ≤ model β μ D C (g τ) x) (σ : SpinConfiguration 2) (i : Fin 2) :
    (bare β T F a σ i - coefficient β D F a * average β T g σ i) ^ 2 ≤
      budget β μ T D C g σ := by
  let π := (updateLaw β T σ).toMeasure
  let f (τ : SpinConfiguration 2) := bare β D F a τ i - coefficient β D F a * g τ i
  have hf : Continuous f :=
    (continuous_bare β D F a i).sub (continuous_const.mul (hg i))
  have ht : bare β T F a σ i = ∫ τ, bare β D F a τ i ∂π :=
    (updates_kernel β hD σ).integral
      (((continuous_clipped i).comp (continuous_reading F a)).integrable_of_hasCompactSupport
        (.of_compactSpace _))
  have he : bare β T F a σ i - coefficient β D F a * average β T g σ i = ∫ τ, f τ ∂π := by
    have hi := (continuous_bare β D F a i).integrable_of_hasCompactSupport
      (μ := π) (.of_compactSpace _)
    have hj := ((hg i).integrable_of_hasCompactSupport (μ := π)
      (.of_compactSpace _)).const_mul (coefficient β D F a)
    rw [ht, show (∫ τ, f τ ∂π) = _ from integral_sub hi hj, integral_const_mul]
    rfl
  rw [he]
  have hsq : (∫ τ, f τ ∂π) ^ 2 ≤ ∫ τ, f τ ^ 2 ∂π := by
    simpa using sq_integral_mul_le (ρ := π) hf (continuous_const (y := (1 : ℝ)))
  refine hsq.trans (integral_mono ((hf.pow 2).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((continuous_error β μ D C hg).integrable_of_hasCompactSupport
      (.of_compactSpace _)) ?_)
  intro τ
  have h₀ : 0 ≤ error β μ D C g τ := loss_nonneg _ _ _
  have hb : |f τ| ≤ Real.sqrt (error β μ D C g τ) / 2 :=
    bare_error hμ hC hF hz (hp τ) τ i
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs, div_pow, Real.sq_sqrt h₀] at h₁
  change f τ ^ 2 ≤ error β μ D C g τ
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
