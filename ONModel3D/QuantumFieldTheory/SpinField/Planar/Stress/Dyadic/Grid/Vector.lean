module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Divergence

import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Current

/-! # The covariance and support of the lattice divergence -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open Displacement
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open QFTInfra.LatticeMaximalCorrelation (shift)
open StatisticalMechanics.Stiffness.Isotropy (signedPermutation_add signedPermutation_single)

variable {ν : Law} {T : SpinConfiguration 2 → Tensor} {B : ℝ} {r : ℕ}

private theorem move_perm (σ : SpinConfiguration 2) (π : Equiv.Perm (Fin 3))
    (s : Fin 3 → Bool) (u : Site) :
    moveSpin u (σ ∘ signedPermutation π (direction ∘ s)) =
      moveSpin (signedPermutation π (direction ∘ s) u) σ ∘ signedPermutation π (direction ∘ s) := by
  funext v
  exact congrArg σ (signedPermutation_add u v)

private theorem step_perm (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (i : Fin 3) :
    signedPermutation π (direction ∘ s) (step (π i)) =
      if s i then step i else -step i := by
  have h : signedPermutation π (direction ∘ s) (step (π i)) =
      Pi.single i ((direction ∘ s) i) := signedPermutation_single _
  rw [h]
  funext j
  by_cases hij : j = i
  · subst j
    cases hs : s i <;> simp [hs, direction]
  cases hs : s i <;> simp [step, hij]

private theorem neg_perm (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (u : Site) :
    signedPermutation π (direction ∘ s) (-u) = -signedPermutation π (direction ∘ s) u := by
  ext i
  simp [signedPermutation]

theorem central_cubic (hT : CubicTensor T) (σ : SpinConfiguration 2)
    (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (i j : Fin 3) :
    central (π i) (fun τ => T τ (π i) (π j)) (σ ∘ signedPermutation π (direction ∘ s)) =
      (direction (s j) : ℝ) * central i (fun τ => T τ i j) σ := by
  change (2 : ℝ)⁻¹ * (T (moveSpin _ _) (π i) (π j) - T (moveSpin _ _) (π i) (π j)) =
    (direction (s j) : ℝ) * ((2 : ℝ)⁻¹ * (T (moveSpin (step i) σ) i j -
      T (moveSpin (-step i) σ) i j))
  rw [move_perm, move_perm, hT, hT, π.symm_apply_apply, π.symm_apply_apply, neg_perm, step_perm]
  cases s i <;> cases s j <;> norm_num [direction] <;> ring

theorem divergence_cubic (hT : CubicTensor T) (σ : SpinConfiguration 2)
    (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (j : Fin 3) :
    divergence T (π j) (σ ∘ signedPermutation π (direction ∘ s)) =
      (direction (s j) : ℝ) * divergence T j σ := by
  rw [divergence, divergence, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  exact Fintype.sum_equiv π.symm _ _ fun i => by
    simpa only [π.apply_symm_apply] using central_cubic hT σ π s (π.symm i) j

theorem divergence_odd (hT : CubicTensor T) (σ : SpinConfiguration 2) (j : Fin 3) :
    divergence T j (σ ∘ Neg.neg) = -divergence T j σ := by
  have he : signedPermutation (Equiv.refl _) (direction ∘ fun _ => false) = Neg.neg := by
    funext x i
    simp [signedPermutation, direction]
  simpa only [Equiv.refl_apply, he, show direction false = -1 from rfl,
    Int.cast_neg, Int.cast_one, neg_one_mul] using
      divergence_cubic hT σ (Equiv.refl _) (fun _ => false) j

theorem divergence_support (hν : IsFreeBoundaryState betaChi ν)
    (h : Local ν T r B) (j : Fin 3) : InBox ν (r + 1) (divergence T j) := by
  have hu (i) : InBox ν r (fun σ => T σ i j) :=
    ⟨h.measurable i j, (h.state i j).1, h.support i j⟩
  exact InBox.sum fun i _ => (hu i).central hν i

theorem divergence_invariant (h : Local ν T r B) (j : Fin 3)
    (O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (σ τ : SpinConfiguration 2)
    (e : ∀ x, (τ x).val = O (σ x).val) : divergence T j τ = divergence T j σ := by
  have hu (v : Site) :
      T (QFTInfra.LatticeMaximalCorrelation.translate v τ) =
        T (QFTInfra.LatticeMaximalCorrelation.translate v σ) :=
    h.invariant O _ _ fun x => e (v + x)
  simp only [divergence, Finset.sum_apply, central, Pi.smul_apply, Pi.sub_apply, shift,
    Function.comp_apply, hu]

theorem divergence_centered (hν : IsFreeBoundaryState betaChi ν)
    (h : Local ν T r B) (j : Fin 3) {μ : Law} (hc : HasCubicSymmetry μ) :
    (∫ σ, divergence T j σ ∂μ.toMeasure) = 0 := by
  have hi := integral_signedPermutation hc (Equiv.refl _) (fun _ => false)
    (divergence_support hν h j).measurable
  have he : signedPermutation (Equiv.refl _) (direction ∘ fun _ => false) = Neg.neg := by
    funext x i
    simp [signedPermutation, direction]
  simp only [he, divergence_odd h.cubic, integral_neg] at hi
  exact neg_eq_self.mp hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
