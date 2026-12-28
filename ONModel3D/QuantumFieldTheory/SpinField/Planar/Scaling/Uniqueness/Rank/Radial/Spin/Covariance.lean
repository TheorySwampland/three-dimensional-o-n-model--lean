module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin.Covariance.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Relative.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read

/-!
# Internal covariance at separated positions

Both words use a common sequence of unit bumps. Orthogonal invariance
holds before taking limits and the positive probe unit has the same
power in every term.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin

open Critical Thermal Filter QFTInfra.Foundation
open NonGaussian (betaChi)
open Collision (State)
open Equator.Magnetic (kernel)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {m n : ℕ}
    {Δ : ↥(clusterLaws ν S p) → ℝ} {σ : ↥(clusterLaws ν S p) → Crossing.Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

include hν hS hp

theorem magnetic_covariant (X : ↥(clusterLaws ν S p))
    (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (i : Fin m → Fin 2) (j : Fin n → Fin 2)
    {x : Config 2 (m+n)} (hx : Function.Injective x) :
    kernel X.val (m+n) (Fin.append i j) x =
      ∑ i' : Fin m → Fin 2, ∑ j' : Fin n → Fin 2,
        coefficient U i i' * coefficient U j j' * kernel X.val (m+n) (Fin.append i' j') x := by
  have ho := Equator.Rigid.cluster_orthogonal hν hS X.property
  obtain ⟨_,_,hm,hk,_⟩ := Equator.Magnetic.reconstructs hν hS hp X.property
  have hl (l : Fin (m+n) → Fin 2) :=
    FirstZero.Ball.word_limit hm.1 hk l hx Rotation.radius_tendsto (Rotation.probes_bump x)
  refine tendsto_nhds_unique (hl (Fin.append i j)) ((tendsto_finsetSum Finset.univ fun i' _ =>
    tendsto_finsetSum Finset.univ fun j' _ => (hl (Fin.append i' j')).const_mul
      (coefficient U i i' * coefficient U j j')).congr fun k => ?_)
  exact (word_covariant U ho hm.1 i j (Rotation.probes x k)).symm

theorem kernel_covariant (d : ∀ X : ↥(clusterLaws ν S p), Bond.Radial X.val (Δ X) (σ X))
    (X : ↥(clusterLaws ν S p)) (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2)
    (i : Fin m → Fin 2) (j : Fin n → Fin 2) {x : Config 2 (m+n)}
    (hx : Function.Injective x) :
    (d X).K (m+n) (Fin.append i j) x =
      ∑ i' : Fin m → Fin 2, ∑ j' : Fin n → Fin 2,
        coefficient U i i' * coefficient U j j' * (d X).K (m+n) (Fin.append i' j') x := by
  have he (l : Fin (m+n) → Fin 2) :
      (d X).K (m+n) l x = kernel X.val (m+n) l x * (d X).unit.val ^ (m+n) :=
    ((eq_div_iff (pow_pos (d X).unit.property _).ne').mp ((d X).probe_kernel l hx)).symm
  refine (he (Fin.append i j)).trans ((congrArg (· * (d X).unit.val ^ (m+n))
    (magnetic_covariant hν hS hp X U i j hx)).trans ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j' _ => ?_
  exact (mul_assoc _ _ _).trans (congrArg (coefficient U i i' * coefficient U j j' * ·)
    (he (Fin.append i' j')).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin
end
