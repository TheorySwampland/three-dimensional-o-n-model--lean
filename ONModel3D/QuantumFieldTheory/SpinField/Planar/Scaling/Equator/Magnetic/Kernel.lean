module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PointVector
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Analytic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Reconstruction
import NonzeroQFT.AngularDensityUniqueness

/-! Choose the separated magnetic kernel intrinsically from the field law.
Its values at distinct points are independent of any reconstruction,
mesh, or choice of approximating lattice representatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open FirstZero.Ball (RealWord word_limit Analytic)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (isOpen_setOf_injective_config)
open Stress (position)
open QFTInfra.WightmanAxiom
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}
    {a : ℕ → Spacing} {M : MomentFamily 2} {K : Kernel 2} {n : ℕ} {y : Config 2 n}

open Classical in
/-- Read a separated configuration by shrinking independent unit bumps.
The value zero at coincidences is a convention. -/
def kernel (μ : FieldLaw 2) : Kernel 2 := fun _ l y =>
  if Function.Injective y then limUnder atTop fun j => RealWord μ l (Rotation.probes y j)
  else 0

theorem kernel_eq (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K)
    (l : Fin n → Fin 2) (hi : Function.Injective y) : kernel μ n l y = K n l y := by
  simp only [kernel, ite_eq_left hi]
  exact (word_limit hm hk l hi Rotation.radius_tendsto (Rotation.probes_bump y)).limUnder_eq

theorem represents (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K) :
    RepresentsSeparated M (kernel μ) := by
  intro k l
  refine ⟨(hk k l).1.congr (fun _ hy => kernel_eq hm hk l hy), ?_⟩
  intro f hf hs
  have he (x : Config 2 k) : (kernel μ k l x : ℂ) * f x = (K k l x : ℂ) * f x := by
    by_cases hx : f x = 0
    · rw [hx, mul_zero, mul_zero]
    have hi : Function.Injective x := fun i j h => by
      by_contra hij
      exact Set.disjoint_left.mp hs (subset_tsupport f hx) ⟨i, j, hij, h⟩
    rw [kernel_eq hm hk l hi]
  dsimp only
  simp_rw [he]
  exact (hk k l).2 f hf hs

theorem analytic (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K) (ha : Analytic K) :
    Analytic (kernel μ) := by
  intro k l x hx
  refine (ha k l x hx).congr ?_
  filter_upwards [(isOpen_setOf_injective_config 2 k).eventually_mem hx] with y hy
  exact (kernel_eq hm hk l hy).symm

/-- The choice of the real kernel can precede the choice of a realizing mesh. -/
theorem reconstructs (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) :
    ∃ (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)),
      Reconstructs μ M W ∧ RepresentsSeparated M (kernel μ) ∧ Analytic (kernel μ) := by
  obtain ⟨M, W, hr⟩ := FirstZero.Heat.cluster_reconstructs hν hS hp hμ
  obtain ⟨K, hk, ha⟩ := FirstZero.Ball.exists_analytic hr
  exact ⟨M, W, hr, represents hr.1 hk, analytic hr.1 hk ha⟩

/-- Read every real spin word along the original realizing sequence. -/
theorem tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun k => law ν S (probeUnit ν S p) (a k)) atTop (𝓝 μ))
    (l : Fin n → Fin 2) (hi : Function.Injective y) {x : ℕ → Fin n → Site}
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y)) :
    Tendsto (fun k => (probeUnit ν S p (a k)).val ^ n * spinMoment ν l (x k)) atTop
      (𝓝 (kernel μ n l y)) := by
  obtain ⟨_, _, hr, hk, _⟩ := reconstructs hν hS hp (μ := μ) ⟨a, ha, hl⟩
  exact tendsto_of_probe hν hS hp ha hl hr.1 hk l hi hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic
end
