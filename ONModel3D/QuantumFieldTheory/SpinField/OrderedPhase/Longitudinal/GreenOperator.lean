module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.GreenScale
public import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! The Green operator in longitudinal-zero/block.md (1)–(2) and sparse.md,
line 55. Restrict the lattice energy along a linear source map. Polarization
commutes with the limit of the finite heat potentials, so the restriction
has a symmetric positive semidefinite representative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open Filter StatisticalMechanics.PhaseDiagram
open Infrared
open scoped Topology InnerProductSpace

variable {N : ℕ+}

private def sourcePair : LinearMap.BilinForm ℝ (Source N) :=
  LinearMap.mk₂ ℝ (fun f g : Source N => pair f g)
    (fun f f' g => map_add (pairLinear g) f f')
    (fun a f g => map_smul (pairLinear g) a f)
    (fun f g g' => by
      simp only [pair, Finsupp.sum, Finsupp.add_apply, inner_add_right, Finset.sum_add_distrib])
    (fun a f g => by
      simp only [pair, Finsupp.sum, Finsupp.smul_apply, inner_smul_right, smul_eq_mul,
        Finset.mul_sum])

private def potentialMap (n : ℕ) : Source N →ₗ[ℝ] Source N where
  toFun := potential n
  map_add' f g := by simp only [potential, map_add, Finset.sum_add_distrib, smul_add]
  map_smul' a f := potential_smul a n f

private def truncatedEnergy (n : ℕ) : QuadraticForm ℝ (Source N) :=
  LinearMap.BilinMap.toQuadraticMap
    (sourcePair.compl₁₂ (laplace.comp (potentialMap n)) (potentialMap n))

private theorem tendsto_truncatedPolar (f g : Source N) :
    Tendsto (fun n => QuadraticMap.polar (truncatedEnergy n) f g) atTop
      (𝓝 (QuadraticMap.polar greenForm f g)) :=
  ((tendsto_cost_potential (f + g)).sub (tendsto_cost_potential f)).sub
    (tendsto_cost_potential g)

private def greenQuadraticForm (N : ℕ+) : QuadraticForm ℝ (Source N) := by
  refine QuadraticMap.ofPolar greenForm ?_ ?_ ?_
  · intro a f
    rw [greenForm_smul, sq, smul_eq_mul]
  · intro f f' g
    refine tendsto_nhds_unique (tendsto_truncatedPolar (f + f') g) ?_
    simpa only [QuadraticMap.polar_add_left] using
      (tendsto_truncatedPolar f g).add (tendsto_truncatedPolar f' g)
  · intro a f g
    refine tendsto_nhds_unique (tendsto_truncatedPolar (a • f) g) ?_
    simpa only [QuadraticMap.polar_smul_left] using
      (tendsto_truncatedPolar f g).const_smul a

variable {I : Type*} [Fintype I]

/-- The lattice Green form restricted to a finite family of sources. -/
theorem exists_green_operator (T : EuclideanSpace ℝ I →ₗ[ℝ] Infrared.Source N) :
    ∃ K : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I,
      K.IsSymmetric ∧ (∀ v, 0 ≤ ⟪v,K v⟫_ℝ) ∧
      ∀ v, ⟪v,K v⟫_ℝ = Infrared.greenForm (T v) := by
  let E := EuclideanSpace ℝ I
  let Q := (greenQuadraticForm N).comp T
  let A := QuadraticMap.associatedHom ℝ Q
  let K : E →ₗ[ℝ] E :=
    { toFun := fun x => (InnerProductSpace.toDual ℝ E).symm
        (LinearMap.toContinuousLinearMap (A x))
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  have h (x y : E) : ⟪K x,y⟫_ℝ = A x y := InnerProductSpace.toDual_symm_apply
  have hk : K.IsSymmetric := fun x y => by
    rw [h, real_inner_comm, h]
    exact QuadraticMap.associated_isSymm ℝ Q x y
  have hd (v : E) : ⟪v,K v⟫_ℝ = greenForm (T v) := by
    rw [real_inner_comm, h]
    exact QuadraticMap.associated_eq_self_apply ℝ Q v
  exact ⟨K, hk, fun v => (greenForm_nonneg (T v)).trans_eq (hd v).symm, hd⟩

/-- The normalization of the Green matrix may include any nonnegative constant. -/
theorem exists_green_operator_scaled (T : EuclideanSpace ℝ I →ₗ[ℝ] Infrared.Source N)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I,
      K.IsSymmetric ∧ (∀ v, 0 ≤ ⟪v,K v⟫_ℝ) ∧
      ∀ v, ⟪v,K v⟫_ℝ = C * Infrared.greenForm (T v) := by
  obtain ⟨K, hs, hp, he⟩ := exists_green_operator T
  refine ⟨C • K, LinearMap.IsSymmetric.smul (by simp) hs, fun v => ?_, fun v => ?_⟩
  · rw [LinearMap.smul_apply, real_inner_smul_right]
    exact mul_nonneg hC (hp v)
  · rw [LinearMap.smul_apply, real_inner_smul_right, he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
