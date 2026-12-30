module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle.Fixed
import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Stabilizer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An even reading of the spins in a box, given the spins outside a
larger box. Its conditional mean exceeds twice its mean by at most
twice the squared Hellinger loss of the common sign quotient. The
reading only has to be measurable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Exterior
open Equator.Window.Ramp.Budget.Trial.Relay
open Equator.Window.Ramp.Budget.Trial.Relay.Angle

local notation "Ω" => SpinConfiguration 2

variable {β : ℝ} {ν : ProbabilityMeasure Ω} {A D : Finset Site} {W : Ω → ℝ}

theorem channel_integral (hν : ResamplesWindow β A ν) (hA : A ⊆ D) (σ : Ω)
    {F : Pattern 2 A → ℝ} (hF : Measurable F) :
    (∫ x, F x * channel β ν D A σ x ∂base ν A) =
      ∫ τ, F (read A τ) ∂(updateLaw β D σ).toMeasure := by
  have hc : Measurable fun x => F x * channel β ν D A σ x :=
    hF.mul (continuous_channel β ν D A σ).measurable
  rw [integral_map (continuous_read A).measurable.aemeasurable hc.aestronglyMeasurable]
  refine (integral_window hν hc).trans
    (Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
      (integral_window (updates_kernel β hA σ).window hF).symm)
  have hp := (windowDensity_pos β ν x).ne'
  change F x * (windowDensity 2 A (β,updateLaw β D σ) x / windowDensity 2 A (β,ν) x) *
    windowDensity 2 A (β,ν) x = F x * windowDensity 2 A (β,updateLaw β D σ) x
  field_simp

private theorem update_even (hW : Measurable W) (hE : ∀ σ, W (turn (-1) σ) = W σ) (σ : Ω) :
    (∫ τ, W τ ∂(updateLaw β D (turn (-1) σ)).toMeasure) =
      ∫ τ, W τ ∂(updateLaw β D σ).toMeasure := by
  rw [turn_rotate,← rotate_updateLaw,rotateLaw,ProbabilityMeasure.toMeasure_map,
    integral_map (rotateConfig (XY.spinMul (-1))).measurable.aemeasurable
      hW.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun τ =>
    (congrArg W (turn_rotate (-1) τ)).symm.trans (hE τ))

theorem even_update (hν : ResamplesWindow β A ν) (hA : A ⊆ D) (hW : Measurable W)
    (h₀ : ∀ σ, 0 ≤ W σ) (h₁ : ∀ σ, W σ ≤ 1) (hdep : DependsOn W (A : Set Site))
    (hE : ∀ σ, W (turn (-1) σ) = W σ) (σ : Ω) :
    (∫ τ, W τ ∂(updateLaw β D σ).toMeasure) ≤
      2 * (∫ τ, W τ ∂ν.toMeasure) + 2 * evenLoss β ν D A σ := by
  let f (x : Pattern 2 A) := W (fillRegion A XY.aligned x)
  have hf : Measurable f := hW.comp (continuous_fill A XY.aligned).measurable
  have he (τ : Ω) : f (read A τ) = W τ :=
    hdep (x := fillRegion A XY.aligned (read A τ)) (y := τ)
      fun x hx => by simp [fillRegion,LayerBridge.Exterior.read,show x ∈ A from hx]
  have hfb (x : Pattern 2 A) : ‖f x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (h₀ _)]
    exact h₁ _
  have hi {g : Pattern 2 A → ℝ} (hg : Continuous g) : Integrable g (base ν A) :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hfi {g : Pattern 2 A → ℝ} (hg : Continuous g) :
      Integrable (fun x => f x * g x) (base ν A) :=
    (hi hg).bdd_mul hf.aestronglyMeasurable (ae_of_all _ hfb)
  have hm : (∫ x, f x ∂base ν A) = ∫ τ, W τ ∂ν.toMeasure := by
    rw [integral_map (continuous_read A).measurable.aemeasurable hf.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ he)
  have hs : (∫ x, f x * signAverage β ν D A σ x ∂base ν A) =
      ∫ τ, W τ ∂(updateLaw β D σ).toMeasure := by
    have h (τ : Ω) : (∫ x, f x * channel β ν D A τ x ∂base ν A) =
        ∫ ξ, W ξ ∂(updateLaw β D τ).toMeasure := by
      rw [channel_integral hν hA τ hf]
      exact integral_congr_ae (ae_of_all _ he)
    calc
      _ = ∫ x, (f x * channel β ν D A σ x + f x * channel β ν D A (turn (-1) σ) x) / 2
          ∂base ν A := integral_congr_ae (ae_of_all _ fun x => by
            unfold signAverage
            ring)
      _ = _ := by
        rw [integral_div,integral_add (hfi (continuous_channel β ν D A σ))
          (hfi (continuous_channel β ν D A (turn (-1) σ))),h σ,h (turn (-1) σ),update_even hW hE σ]
        ring
  have hk : Continuous (signAverage β ν D A σ) := continuous_curry σ (joint_signAverage β ν D A)
  have hl : Continuous fun x => (Real.sqrt (signAverage β ν D A σ x) - Real.sqrt 1)^2 :=
    (hk.sqrt.sub continuous_const).pow 2
  have hfone : Integrable f (base ν A) := by
    simpa only [mul_one] using hfi (continuous_const (y := (1:ℝ)))
  rw [← hs,← hm]
  unfold evenLoss loss
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hfone.const_mul 2)
    ((hi hl).const_mul 2)]
  refine integral_mono (hfi hk) ((hfone.const_mul 2).add ((hi hl).const_mul 2)) fun x => ?_
  have hq := Real.sq_sqrt (signAverage_pos β ν D A σ x).le
  change f x * signAverage β ν D A σ x ≤ 2 * f x + 2 *
    (Real.sqrt (signAverage β ν D A σ x) - Real.sqrt 1)^2
  rw [Real.sqrt_one]
  have hx₀ : 0 ≤ f x := h₀ _
  have hx₁ : f x ≤ 1 := h₁ _
  have h₂ : signAverage β ν D A σ x ≤
      2 + 2 * (Real.sqrt (signAverage β ν D A σ x) - 1)^2 := by
    nlinarith only [hq,sq_nonneg (Real.sqrt (signAverage β ν D A σ x) - 2)]
  have h₃ := mul_le_mul_of_nonneg_left h₂ hx₀
  have h₄ := mul_le_mul_of_nonneg_right hx₁
    (mul_nonneg zero_le_two (sq_nonneg (Real.sqrt (signAverage β ν D A σ x) - 1)))
  linarith only [h₃,h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
