module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip.Support
import Mathlib.Tactic

/-! Average a family of signed inequalities and disintegrate by a resampled column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip

open MeasureTheory ProbabilityTheory Filter Mesh
open scoped Topology

open Finset
variable {ι : Type} {m : ℕ} {Δ b K L A : ℝ}

theorem average {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {u v z : Ω → ℝ}
    {δ L c : ℝ} (hu : Integrable u μ) (hv : Integrable v μ) (hz : Integrable z μ)
    (a : ∀ᵐ ω ∂μ, |u ω| ≤ δ * (L * v ω + c * z ω)) :
    |∫ ω, u ω ∂μ| ≤ δ * (L * (∫ ω, v ω ∂μ) + c * ∫ ω, z ω ∂μ) := by
  refine (abs_integral_le_integral_abs).trans
    ((integral_mono_ae hu.abs (((hv.const_mul L).add (hz.const_mul c)).const_mul δ) a).trans_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (hv.const_mul L) (hz.const_mul c),
    integral_const_mul,integral_const_mul]

variable [Fintype ι] [DecidableEq ι] {g : Sample m ι → ℝ}

theorem integrable_splice (i : ι) (h : Integrable g (law m ι Δ)) :
    Integrable (fun W => ∫ w, g (splice W i w) ∂law m Unit Δ) (law m ι Δ) :=
  ((splice_preserving m Δ i).integrable_comp_of_integrable h).integral_prod_left

theorem integral_splice (i : ι) (h : Integrable g (law m ι Δ)) :
    (∫ W, g W ∂law m ι Δ) =
      ∫ W, ∫ w, g (splice W i w) ∂law m Unit Δ ∂law m ι Δ := by
  have hp := splice_preserving m Δ i
  have hi := hp.integrable_comp_of_integrable h
  have he := integral_map hp.measurable.aemeasurable
    (μ := (law m ι Δ).prod (law m Unit Δ)) (f := g) (by
      rw [hp.map_eq]
      exact h.aestronglyMeasurable)
  rw [hp.map_eq] at he
  exact he.trans (integral_prod _ hi)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip
end
