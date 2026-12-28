module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.ConformalFieldTheory
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Reconstruction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Similar
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Analytic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Symmetry

/-! The Ward criteria at one magnetic cluster point, before selection. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory

open Critical Critical.Interaction Scaling Collision NonGaussian
open Scaling.FirstZero.Ball Filter MeasureTheory
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2} {Δ : ℝ}

/-- All component words on one subsequence have a single joint
reconstruction. No scale invariance or uniqueness assumption is used. -/
theorem analytic_cluster (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) :
    OrthogonalLaw μ ∧ ∃ (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2))
      (K : Kernel 2), Reconstructs μ M W ∧ RepresentsSeparated M K ∧ Analytic K := by
  obtain ⟨M, W, hr⟩ := FirstZero.Heat.cluster_reconstructs hν hS hp hμ
  obtain ⟨K, hk, ha⟩ := exists_analytic hr
  refine ⟨?_, M, W, K, hr, hk, ha⟩
  obtain ⟨a, _, hl⟩ := hμ
  exact orthogonal_of_tendsto hl (fun _ => orthogonal_law hν hS _ _)

/-- A single real Euclidean infinitesimal identity on a local patch suffices
at each higher even component word of the chosen cluster law. -/
theorem patch_of_tested (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hs : Scales μ Δ)
    (ht : ∀ n, 4 ≤ n → Even n → ∀ l : Fin n → Fin 2, Ward.Tested μ Δ l) :
    Patch μ Δ := by
  obtain ⟨ho, M, W, K, hr, hk, ha⟩ := analytic_cluster hν hS hp hμ
  exact Patch.of_conformal hr.1 hk (Ward.of_tested hr hk ha hs ho ht)

theorem patch_iff_tested (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hs : Scales μ Δ) :
    Patch μ Δ ↔ ∀ n, 4 ≤ n → Even n → ∀ l : Fin n → Fin 2, Ward.Tested μ Δ l := by
  refine ⟨fun h => ?_, patch_of_tested hν hS hp hμ hs⟩
  obtain ⟨ho, M, W, K, hr, hk, ha⟩ := analytic_cluster hν hS hp hμ
  exact (Ward.conformal_iff_tested ha (similar hr hk hs) ho hr.1 hk).mp (h.conformal hr hk ha hs)

/-- The real-time test can instead be checked on a given reconstruction,
without comparing its distribution with a separately chosen one. -/
theorem patch_of_realTime (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hs : Scales μ Δ)
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} (hr : Reconstructs μ M W)
    (ht : ∀ n, 4 ≤ n → Even n → ∀ l, Ward.RealTime Δ (W n l)) : Patch μ Δ := by
  obtain ⟨K, hk, ha⟩ := exists_analytic hr
  apply Patch.of_conformal hr.1 hk
  exact Ward.of_realTime hr hk ha hs (analytic_cluster hν hS hp hμ).1 ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory
