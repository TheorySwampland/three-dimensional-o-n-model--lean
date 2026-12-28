module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Wall
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Norm
import Mathlib.Tactic.Linarith

/-! In an even observable the first response vanishes. Its wall
prediction is close to a single common mean in both spin laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open MeasureTheory StatisticalMechanics PhaseDiagram
open FixedCenter.Large.Cylinder (sq_integral_mul_le)
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay
local notation "Ω" => SpinConfiguration 2

def evenTest (F : Ω → ℝ) := ∀ σ, F (rotateConfig (LinearIsometryEquiv.neg ℝ) σ) = F σ

variable {β : ℝ} {μ π ν : ProbabilityMeasure Ω} {D A : Finset Site}
    {F : Ω → ℝ} {b E M : ℝ}

theorem evenTest.zero (h : evenTest F) (β : ℝ) (D : Finset Site) (hf : Continuous F)
    (i : Fin 2) : first β D F i = 0 := by
  let U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 := LinearIsometryEquiv.neg ℝ
  have he := first_rotate β D hf U i
  have hu (x : SpinSpace 2) : U x i = -x i := rfl
  have hr (σ : Ω) : F (rotateConfig U σ) = F σ := h σ
  simp only [hu,hr,neg_mul,integral_neg] at he
  unfold first wall at he ⊢
  linarith

theorem evenTest.linear_eq (h : evenTest F) (β : ℝ) (μ : ProbabilityMeasure Ω)
    (D : Finset Site) (hf : Continuous F) (v : Fin 2 → ℝ) :
    linear β μ D F v = ∫ σ, F σ ∂μ.toMeasure := by
  simp [linear,h.zero β D hf]

theorem WallBound.even (h : WallBound β μ π A D b E) (hf : Continuous F)
    (hs : DependsOn F (A : Set Site)) (he : evenTest F) (hm : Size μ π F M) :
    (∫ σ, (wall β D F σ - ∫ τ, F τ ∂μ.toMeasure)^2 ∂π.toMeasure) ≤ 6*E*M := by
  have hz := prediction_error h.outer h.inner h.region hf hs (continuous_signal _ _ _ _)
    h.range hm.nonneg h.nonneg hm.second hm.fourth h.moment
  simpa only [he.linear_eq β μ D hf] using hz

theorem WallBound.mean (h : WallBound β μ π A D b E) (hf : Continuous F)
    (hs : DependsOn F (A : Set Site)) (he : evenTest F) (hm : Size μ π F M) :
    ((∫ σ, F σ ∂π.toMeasure) - ∫ τ, F τ ∂μ.toMeasure)^2 ≤ 6*E*M := by
  let a := ∫ τ, F τ ∂μ.toMeasure
  have hc : Continuous (fun σ => wall β D F σ - a) :=
    (continuous_wall _ _ hf).sub continuous_const
  have hp := sq_integral_mul_le (ρ := π.toMeasure) hc (continuous_const (y := (1:ℝ)))
  have hi : Integrable (wall β D F) π.toMeasure :=
    (continuous_wall _ _ hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [mul_one,one_pow,integral_sub hi (integrable_const a),integral_const,
    probReal_univ,one_smul] at hp
  refine le_trans ?_ (h.even hf hs he hm)
  rw [h.outer.integral (hf.integrable_of_hasCompactSupport (.of_compactSpace _))]
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end
