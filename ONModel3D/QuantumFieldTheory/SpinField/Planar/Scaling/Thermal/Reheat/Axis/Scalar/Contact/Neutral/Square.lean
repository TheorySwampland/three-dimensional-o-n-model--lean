module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Square.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Norm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The full row estimate for the common sign keeps its strict gain
above two. Taking a square root still leaves a strict gain above one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Neutral

open MeasureTheory StatisticalMechanics PhaseDiagram
open Equator.Window.Ramp.Budget.Trial.Relay.Angle (evenLoss continuous_evenLoss)
open Infrared.Panel.White
open OrderedPhase.Wick (abs_integral_mul_le_sqrt)

local notation "Ω" => SpinConfiguration 2

open FixedCenter.Large.Cylinder (sq_integral_mul_le)

theorem loss_rate :
    ∃ δ C : ℝ, 1 < δ ∧ δ < 3/2 ∧ 1 ≤ C ∧
      ∀ (b : Length.Band) (o : Site) (l d : ℕ), 1 ≤ l → l ≤ d →
        let ν := XY.freeState b
        let D := move o (box d)
        let A := move o (box l)
        (∫ σ, evenLoss b ν D A σ ^ 2 ∂ν.toMeasure) ≤
          (C * (((l:ℝ)/d)^δ)^2)^2 := by
  obtain ⟨γ,K,hγ,hγ',hK,hf⟩ := Tower.square_first Current.bounded_twist
  have hp := zero_lt_two.trans hγ
  obtain ⟨C,hC,h⟩ := Tower.center Current.bounded_twist hK hp hγ' 2 (by decide)
  refine ⟨γ/2,C,by linarith only [hγ],by linarith only [hγ'],hC,?_⟩
  intro b o l d hl hd ν D A
  have hs := Tower.Scale.weaken (Tower.Scale.decay_scale hp hγ') hK
  have ht := h hs (Tower.local_square b) hl hd (hf b l d hl) o
  rw [Tower.Scale.decay_ratio hl (hl.trans hd),Real.rpow_neg (by positivity),
    ← Real.inv_rpow (by positivity),inv_div] at ht
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (l:ℝ)/d),
    show γ/2 * ((2:ℕ):ℝ) = γ by push_cast; ring]
  exact ht

private theorem square_mean {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Continuous f) :
    (∫ σ, f σ^2 ∂μ)^2 ≤ ∫ σ, f σ^4 ∂μ := by
  have ht : (∫ σ, f σ^2 ∂μ)^2 ≤ ∫ σ, (f σ^2)^2 ∂μ := by
    simpa using sq_integral_mul_le (ρ := μ) (hf.pow 2) (continuous_const (y := (1:ℝ)))
  simpa only [← pow_mul] using ht

variable {b : Length.Band} {D : Finset Site} {W : Ω → ℝ} {C B : ℝ}

private theorem project_square (b : Length.Band) (D : Finset Site) (hW : Continuous W) :
    let ν := XY.freeState b
    (∫ σ, (project b D (fun τ => W τ^2) σ)^2 ∂ν.toMeasure) ≤ ∫ σ, W σ^4 ∂ν.toMeasure := by
  intro ν
  have h₂ : Continuous (fun τ => W τ^2) := hW.pow 2
  have h₄ : Continuous (fun τ => W τ^4) := hW.pow 4
  have hi : Integrable (fun τ => W τ^4) ν.toMeasure :=
    h₄.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_update_of_gibbs (XY.freeState_gibbs b) D hi]
  exact integral_mono (((project_continuous b D h₂).pow 2).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (integrable_update_of_gibbs (XY.freeState_gibbs b) D hi)
      fun σ => square_mean (μ := (updateLaw b D σ).toMeasure) hW

theorem mean_square {e : Ω → ℝ} (hW : Continuous W) (he : Continuous e)
    (ht : ∀ σ, |project b D W σ - (∫ τ, W τ ∂(XY.freeState b).toMeasure)|^2 ≤
      e σ * (2*project b D (fun τ => W τ^2) σ +
        4*(∫ τ, W τ^2 ∂(XY.freeState b).toMeasure)))
    (hB : 0 ≤ B) (heB : (∫ σ, e σ^2 ∂(XY.freeState b).toMeasure) ≤ B^2)
    (hC : (∫ σ, W σ^4 ∂(XY.freeState b).toMeasure) ≤ C^4) :
    let ν := XY.freeState b
    (∫ σ, (project b D W σ - (∫ τ, W τ ∂ν.toMeasure))^2 ∂ν.toMeasure) ≤
      6 * B * C^2 := by
  intro ν
  let u : ℝ := ∫ τ, W τ^2 ∂ν.toMeasure
  let g := project b D (fun τ => W τ^2)
  have hg : Continuous g := project_continuous b D (hW.pow 2)
  have hh {f : Ω → ℝ} (hf : Continuous f) (h : (∫ σ, f σ^2 ∂ν.toMeasure) ≤ C^4) :
      (∫ σ, e σ * f σ ∂ν.toMeasure) ≤ B*C^2 := by
    have hei : Integrable (fun σ => e σ^2) ν.toMeasure :=
      (he.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hfi : Integrable (fun σ => f σ^2) ν.toMeasure :=
      (hf.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    refine ((le_abs_self _).trans (abs_integral_mul_le_sqrt hei hfi)).trans
      (mul_le_mul ((Real.sqrt_le_sqrt heB).trans_eq (Real.sqrt_sq hB)) ?_
        (Real.sqrt_nonneg _) hB)
    exact (Real.sqrt_le_left (sq_nonneg _)).mpr (h.trans_eq (by ring))
  have h₁ := hh hg ((project_square b D hW).trans hC)
  have h₂ := hh (continuous_const (y := u)) (by
    simpa only [integral_const,probReal_univ,one_smul] using
      (square_mean (μ := ν.toMeasure) hW).trans hC)
  have h₃ : Integrable (fun σ => 2 * (e σ * g σ)) ν.toMeasure :=
    ((he.mul hg).const_mul 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₄ : Integrable (fun σ => 4 * (e σ * u)) ν.toMeasure :=
    ((he.mul continuous_const).const_mul 4).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (h₃.add h₄)
    (ae_of_all _ fun σ => ?_)).trans ?_
  · have hv := ht σ
    rw [sq_abs] at hv
    exact hv.trans_eq (by dsimp only [u,g,ν,Pi.add_apply]; ring)
  · erw [integral_add h₃ h₄,integral_const_mul,integral_const_mul]
    linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Neutral
end
