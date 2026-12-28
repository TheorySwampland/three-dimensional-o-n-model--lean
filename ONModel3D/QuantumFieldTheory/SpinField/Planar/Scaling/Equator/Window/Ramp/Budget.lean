module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An information budget from product domination. Each factor
of the dominating density can be any continuous reference density,
not necessarily the actual marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy Finset
open Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian
open LayerBridge.Exterior (read continuous_read)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U V : Finset Site} {B : ℝ}

structure Density (U : Finset Site) where
  f : C(Pattern 2 U, ℝ)
  pos : ∀ x, 0 < f x
  mass : (∫ x, f x ∂reference 2 U) = 1

def Density.value (p : Density U) (σ : SpinConfiguration 2) := p.f (read U σ)

def actual (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Finset Site)
    (σ : SpinConfiguration 2) := windowDensity 2 U (betaChi, ν) (read U σ)

theorem positive (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Finset Site)
    (σ : SpinConfiguration 2) : 0 < actual ν U σ := windowDensity_pos _ _ _

theorem continuous_actual (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Finset Site) :
    Continuous (actual ν U) := (windowDensity 2 U _).continuous.comp (continuous_read _)

theorem log_integrable (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Finset Site) :
    Integrable (fun σ => Real.log (actual ν U σ)) ν.toMeasure :=
  ((continuous_actual ν U).log (fun x => (positive ν U x).ne')).integrable_of_hasCompactSupport
    (.of_compactSpace _)

namespace Density

variable (p : Density U)

def ratio (ν : ProbabilityMeasure (SpinConfiguration 2)) (σ : SpinConfiguration 2) :=
  p.value σ / actual ν U σ

theorem ratio_pos (ν : ProbabilityMeasure (SpinConfiguration 2)) (σ : SpinConfiguration 2) :
    0 < p.ratio ν σ := div_pos (p.pos _) (positive ν U σ)

theorem continuous_ratio (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    Continuous (p.ratio ν) :=
  (p.f.continuous.comp (continuous_read U)).div (continuous_actual ν U)
    (fun x => (positive ν U x).ne')

theorem integral_ratio (hν : IsFreeBoundaryState betaChi ν) :
    (∫ σ, p.ratio ν σ ∂ν.toMeasure) = 1 := by
  let F : C(Pattern 2 U, ℝ) := ⟨fun x => p.f x / windowDensity 2 U (betaChi, ν) x,
    p.f.continuous.div (windowDensity 2 U _).continuous fun _ => (windowDensity_pos _ _ _).ne'⟩
  change (∫ σ, observe F σ ∂ν.toMeasure) = 1
  rw [integral_windowDensity (resamplesWindow_of_gibbs (free_isGibbs hν) U)]
  refine Eq.trans ?_ p.mass
  apply integral_congr_ae
  exact ae_of_all _ fun x => div_mul_cancel₀ _ (windowDensity_pos _ _ x).ne'

theorem log_int (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    Integrable (fun σ => Real.log (p.ratio ν σ)) ν.toMeasure :=
  ((p.continuous_ratio ν).log fun σ => (p.ratio_pos ν σ).ne').integrable_of_hasCompactSupport
    (.of_compactSpace _)

theorem correction (hν : IsFreeBoundaryState betaChi ν) :
    (∫ σ, Real.log (p.ratio ν σ) ∂ν.toMeasure) ≤ 0 := by
  have hi := (p.continuous_ratio ν).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have h := integral_mono (p.log_int ν) (hi.sub (integrable_const (1 : ℝ)))
    (fun σ => Real.log_le_sub_one_of_pos (p.ratio_pos ν σ))
  simp only [Pi.sub_apply] at h
  rw [integral_sub hi (integrable_const _), p.integral_ratio hν] at h
  simpa using h

end Density

/-- Product domination by the two comparison factors. -/
structure Split (ν : ProbabilityMeasure (SpinConfiguration 2)) (U V : Finset Site) (B : ℝ) where
  first : Density U
  second : Density V
  upper : ∀ σ, actual ν (U ∪ V) σ ≤ Real.exp B * first.value σ * second.value σ

def info (ν : ProbabilityMeasure (SpinConfiguration 2)) (U V : Finset Site)
    (σ : SpinConfiguration 2) :=
  Real.log (actual ν (U ∪ V) σ) - Real.log (actual ν U σ) - Real.log (actual ν V σ)

theorem info_int (ν : ProbabilityMeasure (SpinConfiguration 2)) (U V : Finset Site) :
    Integrable (info ν U V) ν.toMeasure :=
  ((log_integrable ν _).sub (log_integrable ν _)).sub (log_integrable ν _)

theorem integral_info (ν : ProbabilityMeasure (SpinConfiguration 2)) (U V : Finset Site) :
    (∫ σ, info ν U V σ ∂ν.toMeasure) = Layer.cmi ν ∅ U V := by
  have h₀ : Layer.marginalEntropy ν ∅ = 0 := by
    simp [Layer.marginalEntropy, windowDensity_apply, conditionalDensity, weight, incidentBonds]
  have hi : Integrable (fun σ => Real.log (actual ν (U ∪ V) σ) - Real.log (actual ν U σ))
      ν.toMeasure := (log_integrable ν _).sub (log_integrable ν _)
  unfold info
  rw [integral_sub hi (log_integrable ν V), integral_sub (log_integrable ν _) (log_integrable ν U),
    Layer.cmi, h₀, empty_union, empty_union]
  unfold Layer.marginalEntropy actual
  ring

theorem Split.compare (h : Split ν U V B) (σ : SpinConfiguration 2) :
    info ν U V σ ≤ B + Real.log (h.first.ratio ν σ) + Real.log (h.second.ratio ν σ) := by
  have hp : 0 < h.first.value σ := h.first.pos _
  have hq : 0 < h.second.value σ := h.second.pos _
  have hi := Real.log_le_log (positive ν (U ∪ V) σ) (h.upper σ)
  rw [Real.log_mul (mul_pos (Real.exp_pos _) hp).ne' hq.ne',
    Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp] at hi
  unfold info Density.ratio
  rw [Real.log_div hp.ne' (positive _ _ _).ne', Real.log_div hq.ne' (positive _ _ _).ne']
  linarith only [hi]

theorem Split.budget (h : Split ν U V B) (hν : IsFreeBoundaryState betaChi ν) :
    Layer.cmi ν ∅ U V ≤ B := by
  have hp := h.first.log_int ν
  have hq := h.second.log_int ν
  have hi : Integrable (fun σ => B + Real.log (h.first.ratio ν σ)) ν.toMeasure :=
    (integrable_const _).add hp
  have he := integral_mono (info_int ν U V) (hi.add hq) h.compare
  simp only [Pi.add_apply] at he
  rw [integral_info, integral_add hi hq, integral_add (integrable_const _) hp,
    integral_const, probReal_univ, one_smul] at he
  exact he.trans (by linarith only [h.first.correction hν, h.second.correction hν])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget
end
