module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Resample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Integrability
import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Boundary
import ONModel3D.StatisticalMechanics.GibbsLimit
import Mathlib.Tactic.Linarith

/-! Surface energy estimate for very small probabilities, with one
coefficient for all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Reverse
open Critical NonGaussian Filter MeasureTheory Real
open scoped Topology
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Pressure

variable {β : ℝ}

variable {ν μ : ProbabilityMeasure (SpinConfiguration 2)} {f : Observable}

private theorem surface_card (r : ℕ) :
    ((box (r + 1) \ box r).card : ℝ) ≤ 26 * ((r : ℝ) + 1) ^ 2 := by
  rw [Finset.card_sdiff_of_subset (box_succ r), Nat.cast_sub (Finset.card_le_card (box_succ r)),
    box_card, box_card]
  push_cast
  nlinarith only [Nat.cast_nonneg (α := ℝ) r, sq_nonneg (r : ℝ)]

private theorem surface_compare {r : ℕ} (hf : Test (r + 1) f)
    (hμ : ResamplesWindow β (box (r + 1)) μ)
    (hν : ResamplesWindow β (box (r + 1)) ν) :
    (∫ σ, f σ ∂μ.toMeasure) ≤ exp (248 * |β| * ((box (r + 1) \ box r).card : ℝ)) *
      ∫ σ, f σ ∂ν.toMeasure := by
  let Λ := box (r + 1)
  let F := fun η => f (fillRegion Λ (exterior 0) η)
  have hF : Measurable F := hf.measurable.comp (continuous_fill _ _).measurable
  have he : f = fun σ => F fun i => σ i.val := by
    funext σ
    exact hf.support fun i hi => by simp [fillRegion, show i ∈ Λ from hi]
  have hb (η) : ‖F η‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf.range _).1]
    exact (hf.range _).2
  have hi (ρ : ProbabilityMeasure (SpinConfiguration 2)) :
      Integrable (fun η => F η * windowDensity 2 Λ (β, ρ) η) (reference 2 Λ) :=
    ((windowDensity 2 Λ (β, ρ)).continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _)).bdd_mul hF.aestronglyMeasurable (Eventually.of_forall hb)
  rw [he, integral_window hμ hF, integral_window hν hF, ← integral_const_mul]
  refine integral_mono (hi μ) ((hi ν).const_mul _) ?_
  intro η
  exact (mul_le_mul_of_nonneg_left (Infrared.windowDensity_le β r μ ν η)
    (show 0 ≤ F η from (hf.range _).1)).trans_eq (mul_left_comm _ _ _)

/-- An explicit surface estimate with an absolute finite coefficient. -/
theorem finite_energy :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν → ∀ r : ℕ,
        1 ≤ r → ∀ f, Test r f → ∀ H : ℝ,
      (∫ σ, f σ ∂ν.toMeasure) ≤ exp (-H) →
      average β r f ≤ exp (K * (r : ℝ) ^ 2 - H) := by
  refine ⟨1 + 248 * |NonGaussian.betaChi| * 26,
    by exact le_add_of_nonneg_right (by positivity), ?_⟩
  intro β ν hν
  have hβ : |β| ≤ |NonGaussian.betaChi| :=
    abs_le_abs_of_nonneg hν.pos.le hν.le
  rintro (_ | r) hr f hf H hH
  · omega
  have he := surface_compare hf (freeCube_resamples hr le_rfl)
    (resamplesWindow_of_gibbs (hν.gibbs) _)
  refine he.trans ((mul_le_mul_of_nonneg_left hH (exp_pos _).le).trans ?_)
  rw [← Real.exp_add, Real.exp_le_exp, Nat.cast_succ]
  have hc := mul_le_mul_of_nonneg_left (surface_card r)
    (by positivity : 0 ≤ 248 * |β|)
  have hd := mul_le_mul_of_nonneg_right hβ (sq_nonneg ((r : ℝ) + 1))
  linarith only [hc,hd,sq_nonneg ((r : ℝ) + 1)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse
end
