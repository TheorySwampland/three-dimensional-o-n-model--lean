module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.CubeTable

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Weight

/-! # Cubic covariance of the affine coefficients at a root -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open Mesh.Grid
open scoped ENNReal

open Matrix

variable {I : Type} [Fintype I] {T U : Table I} {ν : Law}
    {π : Equiv.Perm (Fin 3)} {s : Fin 3 → Bool}

theorem chain_affine_cubic (hν : IsFreeBoundaryState betaChi ν) (h : Cube.Rotated π s T U)
    (M : ℝ) (A : Tensor) (y : I × Fin 2 → ℝ) (n : ℕ) :
    chain ν M (affine A T) T y n =
      chain ν M (affine (cubeMatrix π s * A * (cubeMatrix π s)ᵀ) U) U y n := by
  classical
  unfold chain
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : Included T M n i
  · rw [ite_eq_left hi, ite_eq_left ((h.included M n i).mpr hi)]
    let e : Equiv.Perm (Fin n → Posterior.Axis) :=
      Equiv.arrowCongr (Equiv.refl _) (Mesh.Chain.relabel π)
    conv_rhs => rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hp : U.pos ∘ i = fun j => cubeMatrix π s *ᵥ (T.pos ∘ i) j := by
      funext j
      rw [Function.comp_apply, h.pos, Cube.frame_apply]
      rfl
    rw [affine, affine, hp, show e b = Mesh.Chain.relabel π ∘ b from rfl,
      Mesh.Chain.weight_cubic, h.mixed hν]
    ring
  · rw [ite_eq_right hi, ite_eq_right (mt (h.included M n i).mp hi)]

theorem root_affine_cubic (hν : IsFreeBoundaryState betaChi ν) (h : Cube.Rotated π s T U)
    (M : ℝ) (A : Tensor) (σ : SpinConfiguration 2) :
    root ν M (affine A T) T (Cube.spin π s σ) =
      root ν M (affine (cubeMatrix π s * A * (cubeMatrix π s)ᵀ) U) U σ := by
  unfold root
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [h.report_eq, strain, chain_affine_cubic hν h]

theorem centered_affine_cubic (hν : IsFreeBoundaryState betaChi ν)
    (h : Cube.Rotated π s T U) (M : ℝ) (A : Tensor) (σ : SpinConfiguration 2) :
    centered ν (root ν M (affine A T) T) (Cube.spin π s σ) =
      centered ν (root ν M (affine (cubeMatrix π s * A * (cubeMatrix π s)ᵀ) U) U) σ := by
  unfold centered
  rw [← (Cube.spin_preserving π s hν).integral_comp' (root ν M (affine A T) T)]
  simp only [root_affine_cubic hν h]

theorem raw_affine_cubic (hν : IsFreeBoundaryState betaChi ν)
    (W : Window) (H : Marks) (k : ℕ) (ℓ M : ℝ) (A : Tensor)
    (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (σ : SpinConfiguration 2) :
    let P := Net.plan W ν H k ℓ M
    raw ν ℓ M ((k : ℝ) ^ 3) P.law P.data (fun t => affine A (P.data t))
      (σ ∘ signedPermutation π (direction ∘ s)) =
    raw ν ℓ M ((k : ℝ) ^ 3) P.law P.data
      (fun t => affine (cubeMatrix π s * A * (cubeMatrix π s)ᵀ) (P.data t)) σ := by
  dsimp only [raw, Net.plan]
  congr 1
  conv_rhs => rw [← (Cube.preserving π s H).integral_comp']
  apply integral_congr_ae
  filter_upwards [Cube.offset_ae π s H] with ω hω
  exact centered_affine_cubic hν (Cube.rotated_table π s W ν H k ℓ M ω hω) M A σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
