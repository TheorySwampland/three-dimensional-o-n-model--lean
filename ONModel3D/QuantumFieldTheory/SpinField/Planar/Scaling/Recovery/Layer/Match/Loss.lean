module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Reading
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The test in the wired comparison may grow with the microscopic
volume. Keep both second moments in the Cauchy–Schwarz estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open MeasureTheory StatisticalMechanics LayerBridge.Exterior
open FixedCenter.Large.Cylinder (sq_integral_mul_le)
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay
local notation "Ω" => SpinConfiguration 2

private theorem weighted_loss {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {k r f : X → ℝ} (hk : Continuous k) (hr : Continuous r) (hf : Continuous f)
    (hk' : ∀ x, 0 ≤ k x) (hr' : ∀ x, r x ∈ Set.Icc (0 : ℝ) 2) :
    ((∫ x, f x * k x ∂μ) - ∫ x, f x * r x ∂μ)^2 ≤
      loss μ k r * (2 * (∫ x, f x ^ 2 * k x ∂μ) + 4 * ∫ x, f x ^ 2 ∂μ) := by
  have hi {g : X → ℝ} (h : Continuous g) : Integrable g μ :=
    h.integrable_of_hasCompactSupport (.of_compactSpace _)
  let d (x : X) := Real.sqrt (k x) - Real.sqrt (r x)
  let u (x : X) := f x * (Real.sqrt (k x) + Real.sqrt (r x))
  have hd : Continuous d := hk.sqrt.sub hr.sqrt
  have hu : Continuous u := hf.mul (hk.sqrt.add hr.sqrt)
  have h₁ : (∫ x, f x * k x ∂μ) - (∫ x, f x * r x ∂μ) = ∫ x, d x * u x ∂μ := by
    erw [← integral_sub (hi (hf.mul hk)) (hi (hf.mul hr))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only [d,u,Pi.mul_apply]
    rw [show ∀ a b c : ℝ, (a-b) * (c * (a+b)) = c * a^2 - c * b^2 from by intros; ring,
      Real.sq_sqrt (hk' x),Real.sq_sqrt (hr' x).1]
  have h₂ : (∫ x, u x ^ 2 ∂μ) ≤
      2 * (∫ x, f x ^ 2 * k x ∂μ) + 4 * ∫ x, f x ^ 2 ∂μ := by
    have h₂₁ : Integrable (fun x => 2 * (f x ^ 2 * k x)) μ :=
      (hi ((hf.pow 2).mul hk)).const_mul _
    have h₂₂ : Integrable (fun x => 4 * f x ^ 2) μ := (hi (hf.pow 2)).const_mul _
    rw [← integral_const_mul,← integral_const_mul,← integral_add h₂₁ h₂₂]
    refine integral_mono (hi (hu.pow 2)) (h₂₁.add h₂₂) fun x => ?_
    change (f x * (Real.sqrt (k x) + Real.sqrt (r x))) ^ 2 ≤ _
    rw [mul_pow]
    calc
      _ ≤ f x ^ 2 * (2 * k x + 4) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        nlinarith only [Real.sq_sqrt (hk' x),Real.sq_sqrt (hr' x).1,(hr' x).2,
          sq_nonneg (Real.sqrt (k x) - Real.sqrt (r x))]
      _ = _ := by ring
  rw [h₁]
  exact (sq_integral_mul_le hd hu).trans (mul_le_mul_of_nonneg_left h₂ (loss_nonneg ..))

variable {β : ℝ} {μ : ProbabilityMeasure Ω} {A D : Finset Site} {F : Ω → ℝ}

theorem wall_loss (hμ : ResamplesWindow β A μ) (hA : A ⊆ D) (hf : Continuous F)
    (hs : DependsOn F (A : Set Site)) (σ : Ω) (v : Fin 2 → ℝ)
    (hr : ∀ x, model β μ D A v x ∈ Set.Icc (0 : ℝ) 2) :
    (wall β D F σ - linear β μ D F v)^2 ≤
      loss (base μ A) (channel β μ D A σ) (model β μ D A v) *
        (2 * wall β D (F ^ 2) σ + 4 * ∫ τ, F τ ^ 2 ∂μ.toMeasure) := by
  have : IsProbabilityMeasure (base μ A) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_read A).measurable.aemeasurable).mpr
      inferInstance
  have h := weighted_loss (base μ A) (continuous_channel β μ D A σ)
    (continuous_model β μ D A v) (continuous_inside A hf)
    (fun x => (channel_pos ..).le) hr
  have hs' : DependsOn (F ^ 2) (A : Set Site) :=
    fun _ _ he => congrArg (· ^ 2) (hs he)
  rw [wall_eq hμ hA hf hs,linear_eq hμ hA hf hs] at h
  exact h.trans_eq (congrArg (loss _ _ _ * ·) (congrArg₂ (· + ·)
    (congrArg (2 * ·) (wall_eq hμ hA (hf.pow 2) hs' σ))
    (congrArg (4 * ·) (integral_inside μ (hf.pow 2) hs'))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end
