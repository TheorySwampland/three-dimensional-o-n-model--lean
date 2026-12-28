module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Posterior.Site
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Jensen's inequality for the neighbour likelihood mixed over
the posterior. The marginal-log terms cancel after averaging. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Channel

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy Finset
open Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian PhaseDiagram
open LayerBridge.Exterior (read continuous_read)
open scoped InnerProductSpace

variable (ν : State) (i : Site)

def mixture (μ : Measure Field) (σ : Field) : ℝ :=
  Real.log (∫ τ, Real.exp (logRatio ν i σ τ) ∂μ)

theorem continuous_ratio_right (σ : Field) : Continuous (logRatio ν i σ) := by
  have h : Continuous fun τ : Field => (σ, τ) := continuous_const.prodMk continuous_id
  have hc := (continuous_logRatio ν i).comp h
  simpa only [Function.comp_def] using hc

theorem jensen (μ : Measure Field) [IsProbabilityMeasure μ] (σ : Field) :
    (∫ τ, logRatio ν i σ τ ∂μ) ≤ mixture ν i μ σ := by
  have hf := continuous_ratio_right ν i σ
  have hg := convexOn_exp.map_integral_le (μ := μ) (f := logRatio ν i σ)
    Real.continuous_exp.continuousOn isClosed_univ (ae_of_all μ (fun _ => Set.mem_univ _))
    (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hf.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hg)

/-- A bound on the loss with a single posterior. A common estimate
of both spins suffices, whether or not it takes values on the sphere. -/
theorem compare (μ : Measure Field) [IsProbabilityMeasure μ] (σ : Field)
    (e : Field → ℝ) (he : Integrable e μ)
    (hd : ∀ τ, ‖(σ i).val - (τ i).val‖ ≤ e σ + e τ) :
    logRatio ν i σ σ - mixture ν i μ σ ≤
      12 * |betaChi| * (e σ + ∫ τ, e τ ∂μ) + (∫ τ, marginalLog ν i τ ∂μ) -
        marginalLog ν i σ := by
  have hc := (continuous_marginalLog ν i).integrable_of_hasCompactSupport
    (μ := μ) (.of_compactSpace _)
  have hf := continuous_ratio_right ν i σ
  have hi := hf.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have h₁ : Integrable (fun τ => 12 * |betaChi| * (e σ + e τ)) μ :=
    ((integrable_const _).add he).const_mul _
  have h₂ : Integrable (fun τ => 12 * |betaChi| * (e σ + e τ) + marginalLog ν i τ) μ :=
    h₁.add hc
  have hm : (∫ τ, logRatio ν i σ σ - logRatio ν i σ τ ∂μ) ≤
      ∫ τ, 12 * |betaChi| * (e σ + e τ) + marginalLog ν i τ - marginalLog ν i σ ∂μ := by
    apply integral_mono ((integrable_const _).sub hi) (h₂.sub (integrable_const _))
    intro τ
    have hk := (local_bound i σ τ).trans (mul_le_mul_of_nonneg_left (hd τ) (by positivity))
    simp only [Pi.sub_apply, logRatio]
    linarith only [hk]
  rw [integral_sub (integrable_const _) hi, integral_sub h₂ (integrable_const _),
    integral_add h₁ hc, integral_const_mul,
    integral_add (integrable_const _) he] at hm
  simp only [integral_const, probReal_univ, one_smul] at hm
  exact (sub_le_sub_left (jensen ν i μ σ) _).trans hm

theorem mixture_bounded :
    ∃ B : ℝ, ∀ (μ : Measure Field) [IsProbabilityMeasure μ] (σ : Field),
      ‖mixture ν i μ σ‖ ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_logRatio ν i).continuousOn
  refine ⟨B, fun μ _ σ => ?_⟩
  have hf := continuous_ratio_right ν i σ
  have hb (τ : Field) : |logRatio ν i σ τ| ≤ B := by
    rw [← Real.norm_eq_abs]
    exact hB (σ, τ) (Set.mem_univ _)
  have hi := hf.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have he := hf.rexp.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have hl := integral_mono (integrable_const (μ := μ) (-B)) hi
    (fun τ => (abs_le.mp (hb τ)).1)
  have hm := integral_mono he (integrable_const (μ := μ) (Real.exp B))
    (fun τ => Real.exp_le_exp.mpr (abs_le.mp (hb τ)).2)
  simp only [integral_const, probReal_univ, one_smul] at hl hm
  have hg := integral_mono (integrable_const (μ := μ) (Real.exp (-B))) he
    (fun τ => Real.exp_le_exp.mpr (abs_le.mp (hb τ)).1)
  simp only [integral_const, probReal_univ, one_smul] at hg
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨hl.trans (jensen ν i μ σ),
    (Real.log_le_log ((Real.exp_pos _).trans_le hg) hm).trans_eq (Real.log_exp B)⟩

theorem continuous_diagonal : Continuous fun σ : Field => logRatio ν i σ σ := by
  have h : Continuous fun σ : Field => (σ, σ) := continuous_id.prodMk continuous_id
  have hc := (continuous_logRatio ν i).comp h
  simpa only [Function.comp_def] using hc

theorem diagonal :
    (∫ σ, logRatio ν i σ σ ∂ν.toMeasure) =
      Layer.marginalEntropy ν {i} - Layer.E ν {i} := by
  have h : Continuous fun σ : Field => (σ, σ) := continuous_id.prodMk continuous_id
  have hc : Continuous fun σ : Field => localLog i σ σ := by
    simpa only [Function.comp_def] using (continuous_localLog i).comp h
  unfold logRatio
  rw [integral_sub (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((continuous_marginalLog ν i).integrable_of_hasCompactSupport (.of_compactSpace _))]
  unfold localLog marginalLog Layer.marginalEntropy Layer.E Layer.density
  ring

variable {ν}

def observedInfo (T : Table ν) (i : Site) (s : ℝ) :=
  T.H (truth (boundary i)) + T.H (flat {i} s).read -
    T.H (truth (boundary i) ∪ (flat {i} s).read)

theorem decomposition (T : Table ν) (hν : IsFreeBoundaryState betaChi ν) (s : ℝ) :
    T.point i s = (∫ σ, logRatio ν i σ σ ∂ν.toMeasure) - observedInfo T i s := by
  have hj : boundary i ∪ {i} = neighborhood {i} := by
    rw [boundary, union_comm, union_sdiff_of_subset (subset_neighborhood _)]
  have hd : {i} \ boundary i = {i} := sdiff_eq_self_of_disjoint disjoint_sdiff
  have hs : boundary i ⊆ neighborhood {i} := sdiff_subset
  have he : neighborhood {i} \ boundary i = {i} := by
    calc
      _ = (boundary i ∪ {i}) \ boundary i := congrArg (· \ boundary i) hj.symm
      _ = _ := (union_sdiff_left _ _).trans hd
  have hh := Layer.Ramp.entropy hν hs (show neighborhood (neighborhood {i} \ boundary i) ⊆
      neighborhood {i} by rw [he])
  rw [he] at hh
  have hp : ∀ x ∈ sites (flat {i} s).read, Sum.inl x ∈ truth {i} := by
    rw [sites_read]
    exact fun x hx => (mem_truth _ _).mpr hx
  have hn := T.known (B := truth (boundary i) ∪ truth {i})
    (D := (flat {i} s).read) (fun x hx => mem_union_right _ (hp x hx))
  unfold Table.point observedInfo cmi
  rw [diagonal, T.known hp, union_comm (flat {i} s).read,
    show truth {i} ∪ (flat {i} s).read ∪ truth (boundary i) =
      truth (boundary i) ∪ truth {i} ∪ (flat {i} s).read by ac_rfl, hn, ← truth_union, hj,
    T.marginal, T.marginal, T.marginal, hh]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Channel
end
