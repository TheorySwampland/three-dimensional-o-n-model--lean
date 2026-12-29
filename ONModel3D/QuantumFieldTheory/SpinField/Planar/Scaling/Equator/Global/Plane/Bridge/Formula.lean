module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Reveal
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The three-layer formula for an untruncated digit state -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge

open Filter MeasureTheory Set
open scoped Topology
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open UniqueCFT.Entropy
open NonGaussian (betaChi)
open CenterPlane
open Stiffness.Markov (level lower upper given mirror reindex)

variable {s t u : Finset Bit} {ν : ProbabilityMeasure (SpinConfiguration 2)}

open Bits
variable {F : Config → ℝ} {p : ℕ → Finset Bit}

theorem root_limit (hν : IsFreeBoundaryState betaChi ν) (hc : Continuous F)
    (hd : DependsOn F (lower 0 0)) (hf : ∀ σ, 0 < F σ)
    (x : Row s) (hp : Monotone p) (ht : Tendsto p atTop atTop) :
    Tendsto (fun n => ∫ σ in hit x, root ν (pair F) (s ∪ (p n \ s)) σ ∂ν.toMeasure)
      atTop (𝓝 (∫ σ in hit x, F σ ∂ν.toMeasure)) := by
  have he := tendsto_ae_condExp (ℱ := chain s hp) (μ := ν.toMeasure) (pair F)
  rw [revealed s hp ht] at he
  obtain ⟨M,hM⟩ := dominate (continuous_pair hc) ν
  have hi : Integrable F ν.toMeasure := hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← setIntegral_condExp (observed_le 2 (level 0 0)) hi (observed_hit x)]
  refine tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun _ => (measurable_root ..).aestronglyMeasurable) (integrable_const M)
    (fun _ => ae_restrict_of_ae (hM _)) (ae_restrict_of_ae ?_)
  filter_upwards [he,conditional_root hν hc hd hf] with σ he' hs
  change Tendsto _ _ (𝓝 (given ν (level 0 0) F σ))
  rw [← hs]
  exact he'.sqrt

/-- The off-diagonal matrix element is an integral of one continuous
three-layer factor over a local event of the original spin law. -/
theorem matrix_entry (hν : IsFreeBoundaryState betaChi ν) (hc : Continuous F)
    (hd : DependsOn F (lower 0 0)) (hf : ∀ σ, 0 < F σ) {x y : Row s} (hw : Ratio x y F) :
    localState (data ν) s x y = ∫ σ in hit x, F σ ∂ν.toMeasure := by
  obtain ⟨q,hq,hq'⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset Bit)
  have h := (gibbs_iff_specification _ _).mp (free_isGibbs hν) (area s)
  refine tendsto_nhds_unique ((tendsto_reduction_apply _ x y).comp hq') ?_
  exact (root_limit hν hc hd hf x hq hq').congr' (.of_forall fun _ =>
    (reduction_eq hc hw h disjoint_sdiff_self_right).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge
end
