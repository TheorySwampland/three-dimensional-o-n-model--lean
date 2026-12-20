module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-! Removing the positive bond weight in continuity/resample.md, (4).
The equality at the weight absorbs a constant shift of a signed test.
A bounded approximation then removes the weight almost everywhere. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden

open MeasureTheory Filter
open scoped Topology

variable {Ω E : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] [TopologicalSpace E] [CompactSpace E]
  {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {p : Ω → E} {F : Ω → ℝ} {w : E → ℝ}

private theorem integral_weighted_le (hp : Continuous p) (hF : Continuous F)
    (hw : Continuous w) (hw0 : ∀ y, 0 ≤ w y)
    (hle : ∀ H : C(E,ℝ), (∀ y, 0 ≤ H y) →
      (∫ x, H (p x) * F x ∂μ) ≤ ∫ x, H (p x) * F x ∂ν)
    (he : (∫ x, w (p x) * F x ∂μ) = ∫ x, w (p x) * F x ∂ν) (G : C(E,ℝ)) :
    (∫ x, w (p x) * (G (p x) * F x) ∂μ) ≤ ∫ x, w (p x) * (G (p x) * F x) ∂ν := by
  let V : C(E,ℝ) := ⟨fun y => w y * (‖G‖ + G y),hw.mul (continuous_const.add G.continuous)⟩
  have hv (y : E) : 0 ≤ V y := by
    apply mul_nonneg (hw0 y)
    exact neg_le_iff_add_nonneg.mp ((neg_le_abs (G y)).trans (G.norm_coe_le_norm y))
  have hshift (ρ : Measure Ω) [IsFiniteMeasure ρ] :
      (∫ x, V (p x) * F x ∂ρ) = ‖G‖ * (∫ x, w (p x) * F x ∂ρ) +
        ∫ x, w (p x) * (G (p x) * F x) ∂ρ := by
    have h₁ : Integrable (fun x => w (p x) * F x) ρ :=
      ((hw.comp hp).mul hF).integrable_of_hasCompactSupport (.of_compactSpace _)
    have h₂ : Integrable (fun x => w (p x) * (G (p x) * F x)) ρ :=
      ((hw.comp hp).mul ((G.continuous.comp hp).mul hF)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [← integral_const_mul,← integral_add (h₁.const_mul _) h₂]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change w (p x) * (‖G‖ + G (p x)) * F x = _
    ring
  have h := hle V hv
  rw [hshift,hshift,he] at h
  exact le_of_add_le_add_left h

theorem integral_eq_of_saturation (hp : Continuous p) (hF : Continuous F)
    (hw : Continuous w) (hw0 : ∀ y, 0 ≤ w y)
    (hμ : ∀ᵐ x ∂μ, 0 < w (p x)) (hν : ∀ᵐ x ∂ν, 0 < w (p x))
    (hle : ∀ H : C(E,ℝ), (∀ y, 0 ≤ H y) →
      (∫ x, H (p x) * F x ∂μ) ≤ ∫ x, H (p x) * F x ∂ν)
    (he : (∫ x, w (p x) * F x ∂μ) = ∫ x, w (p x) * F x ∂ν) (H : C(E,ℝ)) :
    (∫ x, H (p x) * F x ∂μ) = ∫ x, H (p x) * F x ∂ν := by
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have hd (n : ℕ) (y : E) : 0 < w y + ε n := add_pos_of_nonneg_of_pos (hw0 y) (hε n)
  let G (n : ℕ) : C(E,ℝ) := ⟨fun y => H y / (w y + ε n),
    H.continuous.div (hw.add continuous_const) (fun y => (hd n y).ne')⟩
  have ht (ρ : Measure Ω) [IsFiniteMeasure ρ] (hρ : ∀ᵐ x ∂ρ, 0 < w (p x)) :
      Tendsto (fun n => ∫ x, w (p x) * (G n (p x) * F x) ∂ρ) atTop
        (𝓝 (∫ x, H (p x) * F x ∂ρ)) := by
    have hmul (n : ℕ) (x : Ω) : w (p x) * (G n (p x) * F x) =
        w (p x) / (w (p x) + ε n) * (H (p x) * F x) := by
      change w (p x) * (H (p x) / (w (p x) + ε n) * F x) = _
      ring
    simp_rw [hmul]
    have hc : Continuous (fun x => H (p x) * F x) := (H.continuous.comp hp).mul hF
    refine tendsto_integral_of_dominated_convergence (fun x => ‖H (p x) * F x‖)
      (fun n => (((hw.div (hw.add continuous_const) (fun y => (hd n y).ne')).comp hp).mul
        hc).aestronglyMeasurable)
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _)).norm ?_ ?_
    · intro n
      filter_upwards with x
      rw [norm_mul,Real.norm_of_nonneg (div_nonneg (hw0 _) (hd n _).le)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((div_le_one (hd n _)).mpr (le_add_of_nonneg_right (hε n).le))
    · filter_upwards [hρ] with x hx
      have heps : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hconst : Tendsto (fun _ : ℕ => w (p x)) atTop (𝓝 (w (p x))) := tendsto_const_nhds
      have ht' := hconst.div (hconst.add heps) (by rw [add_zero]; exact hx.ne')
      rw [add_zero,div_self hx.ne'] at ht'
      simpa only [Pi.div_apply,one_mul] using ht'.mul_const (H (p x) * F x)
  refine tendsto_nhds_unique_of_eventuallyEq (ht μ hμ) (ht ν hν) ?_
  filter_upwards with n
  refine (integral_weighted_le hp hF hw hw0 hle he (G n)).antisymm ?_
  simpa only [ContinuousMap.neg_apply,neg_mul,mul_neg,integral_neg,neg_le_neg_iff] using
    integral_weighted_le hp hF hw hw0 hle he (-(G n))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden
