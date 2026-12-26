module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Homogeneous
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Integral
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Symmetry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe

/-! The common dilated Gaussian readings identify a power kernel and
remove contact terms in the covariance of every cluster law. The unit
change is a single positive constant shared by the entire mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical Critical.Interaction NonGaussian Collision Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {p : RealTest} {Δ : ℝ}
  {μ : FieldLaw 2} {D : Set (Point 2)} {A : Source}

theorem represent_cluster (h : Regular ν (probeUnit ν S p) Δ) (hS : IsRawField S) (hp : p ≠ 0)
    {K : Heat.Shape} (hg : GridLimit ν (probeUnit ν S p) K)
    (hm : μ ∈ clusterLaws ν S p) : Heat.Represents μ K := by
  obtain ⟨a, ha, hl⟩ := Heat.cluster_limit h.free hS hp hm
  exact Heat.integrate h hS ha hl
    (fun _ _ hxy => (hg.tendsto_grid hxy).comp (Ratio.tendsto_atBot_of_vanishing ha))

theorem common_power (h : Regular ν (probeUnit ν S p) Δ) (hS : IsRawField S)
    (hp : GaussianProbe p)
    (hr : ∀ r : Spacing, Tendsto (fun a => probeNorm ν S p (Dilation.mesh r a) /
      probeNorm ν S p a) atBot (𝓝 (r.val ^ Δ))) :
    ∃ c : ℝ, 0 < c ∧ GridLimit ν (probeUnit ν S p) (fun x y => c * powerKernel Δ x y) := by
  obtain ⟨K, hg, hrad⟩ := Heat.common_grid h hS hp hr
  obtain ⟨c, hc⟩ := Heat.homogeneous h hg hrad
  have hk : GridLimit ν (probeUnit ν S p) (fun x y => c * powerKernel Δ x y) := by
    intro x y hxy
    dsimp only
    rw [← hc x y hxy]
    exact hg x y hxy
  refine ⟨c, ?_, hk⟩
  obtain ⟨μ, hm⟩ := cluster_nonempty h.free hS hp.ne_zero
  have ht : 0 < pair μ plateau plateau := by
    unfold pair windowPair
    simp only [← sq]
    exact mul_pos two_pos ((cluster_unit h.free hS hp.ne_zero hm).1.2 0 plateau plateau_ne_zero)
  rw [(represent_cluster h hS hp.ne_zero hk hm plateau plateau).2] at ht
  by_contra! hn
  refine ht.not_ge (integral_nonpos fun u => ?_)
  have hv : 0 ≤ powerKernel Δ u.1 u.2 := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn hv)
      (plateau_nonneg _)) (plateau_nonneg _)

/-- This stage does not identify the higher moments of different cluster points. -/
theorem grid_of_local (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : GaussianProbe p) (ho : IsOpen D) (hne : D.Nonempty) (ha : SupportedIn D A)
    (hl : LocalConvergence ν S p D A) :
    ∃ (Δ : ℝ) (d : Spacing), Regular ν (adjust d (probeUnit ν S p)) Δ ∧
      GridLimit ν (adjust d (probeUnit ν S p)) (powerKernel Δ) := by
  obtain ⟨Δ, h, hr⟩ := variation_of_local hν hS hp.ne_zero ho hne ha hl
  obtain ⟨c, hc, hg⟩ := common_power h hS hp hr
  let d : Spacing := ⟨(Real.sqrt c)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hc)⟩
  refine ⟨Δ, d, h.adjust d, ?_⟩
  intro x y hxy a hvan u v hu hv
  have ht := (hg x y hxy a hvan u v hu hv).const_mul (d.val ^ 2)
  have he : d.val ^ 2 * c = 1 := by
    change (Real.sqrt c)⁻¹ ^ 2 * c = 1
    rw [inv_pow, Real.sq_sqrt hc.le, inv_mul_cancel₀ hc.ne']
  rw [← mul_assoc, he, one_mul] at ht
  simpa only [adjust, mul_pow, mul_assoc] using ht

theorem covariance_of_mesh (h : Regular ν z Δ) (hS : IsRawField S)
    (hg : GridLimit ν z (powerKernel Δ)) {a : ℕ → Spacing} (ha : Vanishing a)
    (hl : HasFieldLimit atTop (fun j => law ν S z (a j)) μ) : UnitCovariance μ Δ := by
  have ho := orthogonal_of_tendsto hl.1 (fun j => orthogonal_law h.free hS z (a j))
  have he : Heat.Sampled ν z a (powerKernel Δ) :=
    fun _ _ hxy => (hg.tendsto_grid hxy).comp (Ratio.tendsto_atBot_of_vanishing ha)
  intro f g
  obtain ⟨hi, hp⟩ := Heat.integrate h hS ha hl he f g
  exact ⟨hi, (magnetic_pair_of_orthogonal ho (hasProducts_limit hl) f g).trans (congrArg _ hp)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
