module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Increment
import Mathlib.Analysis.SpecificLimits.Basic

/-! Summable differences give a physical L² limit with the prescribed
exterior readings. A fixed larger ball also contains the limit of
approximants supported at radii tending to a smaller radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Sphere

open QFTInfra.Foundation Filter
open Stress.Shear.Net
open scoped Topology InnerProductSpace

variable {μ : FieldLaw 2} {ι : Type*} {C q : ℝ}
  {P : ℕ → Space μ} {T : ι → Space μ} {b : ι → ℝ}

private theorem limit_with_readings (hq : q < 1)
    (hstep : ∀ n, ‖P (n + 1) - P n‖ ≤ C * q ^ n)
    (hread : ∀ i, Tendsto (fun n => ⟪P n, T i⟫_ℝ) atTop (𝓝 (b i))) :
    ∃ v : Space μ, Tendsto P atTop (𝓝 v) ∧ ∀ i, ⟪v, T i⟫_ℝ = b i := by
  have hd (n : ℕ) : dist (P n) (P (n + 1)) ≤ C * q ^ n := by
    rw [dist_comm, dist_eq_norm]
    exact hstep n
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q C hq hd)
  exact ⟨v, hv, fun i => tendsto_nhds_unique (hv.inner tendsto_const_nhds) (hread i)⟩

private theorem local_of_tendsto {x : Point 2} {r : ℝ} {v : Space μ}
    (hv : Tendsto P atTop (𝓝 v)) (hlocal : ∀ᶠ n in atTop, P n ∈ localSpace μ x r) :
    v ∈ localSpace μ x r :=
  (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hv hlocal

theorem limit {x : Point 2} {r : ℝ} (hq : q < 1)
    (hstep : ∀ n, ‖P (n + 1) - P n‖ ≤ C * q ^ n)
    (hlocal : ∀ᶠ n in atTop, P n ∈ localSpace μ x r)
    (hread : ∀ i, Tendsto (fun n => ⟪P n, T i⟫_ℝ) atTop (𝓝 (b i))) :
    ∃ v : Space μ, v ∈ localSpace μ x r ∧ Tendsto P atTop (𝓝 v) ∧
      ∀ i, ⟪v, T i⟫_ℝ = b i := by
  obtain ⟨v, hv, he⟩ := limit_with_readings hq hstep hread
  exact ⟨v, local_of_tendsto hv hlocal, hv, he⟩

theorem limit_above {x : Point 2} {r : ℝ} {ρ : ℕ → ℝ} (hq : q < 1)
    (hstep : ∀ n, ‖P (n + 1) - P n‖ ≤ C * q ^ n)
    (hρ : Tendsto ρ atTop (𝓝 r))
    (hlocal : ∀ᶠ n in atTop, P n ∈ localSpace μ x (ρ n))
    (hread : ∀ i, Tendsto (fun n => ⟪P n, T i⟫_ℝ) atTop (𝓝 (b i))) :
    ∃ v : Space μ, (∀ s > r, v ∈ localSpace μ x s) ∧ Tendsto P atTop (𝓝 v) ∧
      ∀ i, ⟪v, T i⟫_ℝ = b i := by
  obtain ⟨v, hv, he⟩ := limit_with_readings hq hstep hread
  refine ⟨v, fun s hs => local_of_tendsto hv ?_, hv, he⟩
  filter_upwards [hlocal, hρ.eventually_lt_const hs] with n hn hrs
  exact Law.localSpace_mono μ x hrs.le hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Sphere
end
