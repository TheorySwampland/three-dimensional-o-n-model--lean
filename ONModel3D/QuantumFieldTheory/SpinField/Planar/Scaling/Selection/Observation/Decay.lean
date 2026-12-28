module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Stationary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh

/-! The actual infinitesimal velocities detect precisely whether each
cluster is a fixed point. The exponents of different clusters need not
have been identified. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation

open Critical Critical.Interaction NonGaussian Filter MeasureTheory
open Speed (spacing)
open Equator.Orbit
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

include hν hS hp

theorem tendsto_deriv_read (ht : Tendsto t atTop atTop)
    (hY : Tendsto (fun j => law ν S (probeUnit ν S p) (spacing (t j))) atTop (𝓝 μ))
    (i : Separate.Test) :
    Tendsto (fun j => deriv (fun s => Separate.read i (law ν S (probeUnit ν S p) (spacing s)))
      (t j)) atTop (𝓝 (response i p μ)) := by
  have ha : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hl := probe_limit_of_tendsto hν hS hp ha hY
  refine (sync_response hl i p).congr' ?_
  filter_upwards [ht.eventually (eventually_hasDerivAt hν hS hp)] with j hj
  exact (hj i).deriv.symm

theorem tendsto_deriv_log_norm (ht : Tendsto t atTop atTop)
    (hY : Tendsto (fun j => law ν S (probeUnit ν S p) (spacing (t j))) atTop (𝓝 μ))
    {Δ : ℝ} (hd : Scales μ Δ) :
    Tendsto (fun j => deriv (fun s => Real.log (probeNorm ν S p (spacing s))) (t j))
      atTop (𝓝 (-Δ)) := by
  have ha : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hl := probe_limit_of_tendsto hν hS hp ha hY
  rw [← rate_eq_neg hν hS hp (μ := μ) ⟨_, ha, hY⟩ hd]
  refine (sync_rate hl p).congr' ?_
  filter_upwards [ht.eventually (eventually_pos hν hS hp)] with j hj
  exact (hasDerivAt_log_norm hS hj).deriv.symm

/-- Qualitative form of stationarity on the full positive spacing axis. -/
theorem scales_iff_deriv_tendsto_zero :
    (∀ μ ∈ clusterLaws ν S p, ∃ Δ : ℝ, Scales μ Δ) ↔
      ∀ i : Separate.Test, Tendsto
        (deriv (fun s => Separate.read i (law ν S (probeUnit ν S p) (spacing s))))
        atTop (𝓝 0) := by
  constructor
  · intro h i
    apply tendsto_of_seq_tendsto
    intro s hs
    refine tendsto_of_subseq_tendsto fun k hk => ?_
    have hv : Vanishing (spacing ∘ s ∘ k) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (hs.comp hk)
    obtain ⟨j, P, hj, hl, _⟩ := probe_extract hν hS hp hv
    have hm : P ∈ clusterLaws ν S p := ⟨_, hv.subseq hj, hl.1⟩
    obtain ⟨Δ, hd⟩ := h P hm
    refine ⟨j, ?_⟩
    rw [← response_zero hν hS hp hm hd i]
    exact tendsto_deriv_read hν hS hp ((hs.comp hk).comp hj.tendsto_atTop) hl.1 i
  · intro h P hm
    apply (scales_iff_zero_orbit hν hS hp hm).mpr
    intro d i
    obtain ⟨s, hs, hY⟩ := realization (timeAct_mem hν hS hp hm d)
    exact tendsto_nhds_unique (tendsto_deriv_read hν hS hp hs hY i) ((h i).comp hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation
