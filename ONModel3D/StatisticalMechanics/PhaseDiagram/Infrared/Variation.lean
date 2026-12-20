module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Ring

/-! Integration by parts for a change of variables with a real energy
tilt. Compactness provides the derivative bound uniformly in the sample
on a closed interval around the differentiation point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open Filter MeasureTheory
open scoped Topology

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem hasDerivAt_integral_compact (A B : ℝ → Ω → ℝ) (hA : ∀ t, Continuous (A t))
    (hB : Continuous (Function.uncurry B))
    (hd : ∀ t σ, HasDerivAt (fun r => A r σ) (B t σ) t) (t : ℝ) :
    HasDerivAt (fun r => ∫ σ, A r σ ∂μ) (∫ σ, B t σ ∂μ) t := by
  have hc := (isCompact_Icc (a := t - 1) (b := t + 1)).prod (isCompact_univ (X := Ω))
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hB.continuousOn
  have ht : Continuous (B t) := hB.comp (continuous_const.prodMk continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := A) (F' := B)
    (x₀ := t) (s := Set.Icc (t - 1) (t + 1)) (bound := fun _ => C)
    (Icc_mem_nhds (sub_lt_self _ one_pos) (lt_add_one _))
    (Eventually.of_forall fun r => (hA r).aestronglyMeasurable)
    ((hA t).integrable_of_hasCompactSupport (.of_compactSpace _)) ht.aestronglyMeasurable
    (Eventually.of_forall fun σ r hr => hC (r,σ) ⟨hr,Set.mem_univ _⟩)
    (integrable_const _) (Eventually.of_forall fun σ r _ => hd r σ)).2

/-- With energy derivative `-D`, the logarithmic variation of the
exponential factor contributes `-β * D` at the identity. -/
theorem integral_variation {φ : ℝ → Ω → Ω} {F G E D : Ω → ℝ} {β : ℝ}
    (hφ : Continuous (Function.uncurry φ)) (h0 : ∀ σ, φ 0 σ = σ)
    (hF : Continuous F) (hG : Continuous G) (hE : Continuous E) (hD : Continuous D)
    (hdF : ∀ t σ, HasDerivAt (fun r => F (φ r σ)) (G (φ t σ)) t)
    (hdE : ∀ t σ, HasDerivAt (fun r => E (φ r σ)) (-D (φ t σ)) t)
    (hi : ∀ t, (∫ σ, F (φ t σ) * Real.exp (β * (E (φ t σ) - E σ)) ∂μ) = ∫ σ, F σ ∂μ) :
    (∫ σ, G σ ∂μ) = β * ∫ σ, F σ * D σ ∂μ := by
  let W (t : ℝ) (σ : Ω) := Real.exp (β * (E (φ t σ) - E σ))
  let A (t : ℝ) (σ : Ω) := F (φ t σ) * W t σ
  let B (t : ℝ) (σ : Ω) := (G (φ t σ) - β * (F (φ t σ) * D (φ t σ))) * W t σ
  have hw : Continuous (Function.uncurry W) :=
    (continuous_const.mul ((hE.comp hφ).sub (hE.comp continuous_snd))).rexp
  have ha (t : ℝ) : Continuous (A t) :=
    ((hF.comp hφ).mul hw).comp (continuous_const.prodMk continuous_id)
  have hb : Continuous (Function.uncurry B) :=
    ((hG.comp hφ).sub (continuous_const.mul ((hF.comp hφ).mul (hD.comp hφ)))).mul hw
  have hd (t : ℝ) (σ : Ω) : HasDerivAt (fun r => A r σ) (B t σ) t := by
    have h := (hdF t σ).mul (((hdE t σ).sub_const (E σ)).const_mul β).exp
    convert h using 1
    unfold B W
    ring
  have ht := hasDerivAt_integral_compact (μ := μ) A B ha hb hd 0
  have hz := ht.unique ((hasDerivAt_const (0 : ℝ) (∫ σ, F σ ∂μ)).congr_of_eventuallyEq
    (Eventually.of_forall hi))
  have hg := hG.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have hfd : Integrable (fun σ => F σ * D σ) μ :=
    (hF.mul hD).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [B,W,h0,sub_self,mul_zero,Real.exp_zero,mul_one] at hz
  rwa [integral_sub hg (hfd.const_mul β),integral_const_mul,sub_eq_zero] at hz

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
