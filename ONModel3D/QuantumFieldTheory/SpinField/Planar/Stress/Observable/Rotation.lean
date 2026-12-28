module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Unit

/-!
# Equivariance of the signed matrix coefficient

Rotating the local observable acts on the input side of the matrix-element
average. Reindexing by right multiplication transfers this action to the
test tensor without changing the polarizations used to measure the factors.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction MeasureTheory
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

private abbrev AxisPerm := Equiv.Perm (Fin 3)
private abbrev Signs := Fin 3 → Bool

private def rightSigns (π : AxisPerm) (t : Signs) : Equiv.Perm Signs where
  toFun s i := if t (π i) then s i else !(s i)
  invFun s i := if t (π i) then s i else !(s i)
  left_inv s := by
    funext i
    cases h : t (π i) <;> simp [h]
  right_inv s := by
    funext i
    cases h : t (π i) <;> simp [h]

private theorem rightSigns_direction (π : AxisPerm) (t s : Signs) (i : Fin 3) :
    direction (rightSigns π t s i) = direction (s i) * direction (t (π i)) := by
  cases ht : t (π i) <;> cases hs : s i <;> simp [direction, rightSigns, ht, hs]

private theorem right_comp (π ρ : AxisPerm) (s t : Signs) :
    signedPermutation π (direction ∘ s) ∘ signedPermutation ρ (direction ∘ t) =
      signedPermutation (ρ * π) (direction ∘ rightSigns π t s) := by
  funext x i
  simp only [Function.comp_apply, signedPermutation, rightSigns_direction,
    Equiv.Perm.mul_apply, mul_assoc]

private theorem sum_right (ρ : AxisPerm) (t : Signs) (f : AxisPerm → Signs → ℝ) :
    (∑ π, ∑ s, f (ρ * π) (rightSigns π t s)) = ∑ π, ∑ s, f π s := by
  simp_rw [fun π => Equiv.sum_comp (rightSigns π t) (f (ρ * π))]
  exact Equiv.sum_comp (Equiv.mulLeft ρ) fun π => ∑ s, f π s

theorem cubeMatrix_transpose (ρ : Equiv.Perm (Fin 3)) (t : Fin 3 → Bool) :
    (cubeMatrix ρ t).transpose = cubeMatrix ρ.symm (t ∘ ρ.symm) := by
  ext i j
  by_cases h : ρ j = i
  · subst i
    simp [cubeMatrix]
  · have h' : ρ.symm i ≠ j := fun e => h (by rw [← e, ρ.apply_symm_apply])
    simp [cubeMatrix, h, h']

theorem cubeMatrix_pullback (ρ : Equiv.Perm (Fin 3)) (t : Fin 3 → Bool)
    (A : Tensor) (i j : Fin 3) :
    ((cubeMatrix ρ t).transpose * A * cubeMatrix ρ t) i j =
      (direction (t (ρ.symm i)) : ℝ) * (direction (t (ρ.symm j)) : ℝ) *
        A (ρ.symm i) (ρ.symm j) := by
  have h := cubeMatrix_conjugate ρ.symm (t ∘ ρ.symm) A i j
  rw [← cubeMatrix_transpose, Matrix.transpose_transpose] at h
  exact h

theorem contraction_pullback (ρ : Equiv.Perm (Fin 3)) (t : Fin 3 → Bool)
    (A T : Tensor) :
    contraction ((cubeMatrix ρ t).transpose * A * cubeMatrix ρ t) T =
      contraction A (cubeMatrix ρ t * T * (cubeMatrix ρ t).transpose) := by
  symm
  unfold contraction
  refine Fintype.sum_equiv ρ _ _ fun i => Fintype.sum_equiv ρ _ _ fun j => ?_
  rw [cubeMatrix_conjugate, cubeMatrix_pullback, ρ.symm_apply_apply, ρ.symm_apply_apply]
  ring

private theorem right_conjugate (π ρ : AxisPerm) (s t : Signs) (A : Tensor) :
    let M := cubeMatrix (ρ * π) (rightSigns π t s)
    let P := cubeMatrix ρ t
    M * (P.transpose * A * P) * M.transpose = cubeMatrix π s * A * (cubeMatrix π s).transpose := by
  ext i j
  simp only [cubeMatrix_conjugate, cubeMatrix_pullback, Equiv.Perm.mul_apply,
    Equiv.symm_apply_apply, rightSigns_direction, Int.cast_mul]
  cases t (π i) <;> cases t (π j) <;>
    simp [show direction true = 1 from rfl, show direction false = -1 from rfl]

theorem projectAlong_rotate (c : Part) (A : Tensor) (X : Observable)
    (ρ : Equiv.Perm (Fin 3)) (t : Fin 3 → Bool) :
    projectAlong c A (fun σ => X (σ ∘ signedPermutation ρ (direction ∘ t))) =
      projectAlong c ((cubeMatrix ρ t).transpose * A * cubeMatrix ρ t) X := by
  funext σ
  rw [projectAlong_apply, projectAlong_apply]
  congr 1
  conv_rhs => rw [← sum_right ρ t]
  simp only [Function.comp_assoc, right_comp, right_conjugate]

theorem IsScalarProbe.rotate {X : Observable} (hX : IsScalarProbe X)
    (ρ : Equiv.Perm (Fin 3)) (t : Fin 3 → Bool) :
    IsScalarProbe (fun σ => X (σ ∘ signedPermutation ρ (direction ∘ t))) := by
  obtain ⟨r, hr⟩ := hX.supported
  refine ⟨hX.bounded.reindex _, ⟨r, ?_⟩, ?_⟩
  · intro σ τ h
    exact hr fun x hx => h _ (signedPermutation_mem_box ρ t hx)
  · intro O σ τ h
    exact hX.orthogonal O _ _ fun x => h (signedPermutation ρ (direction ∘ t) x)

/-- Spatial signed permutations rotate the signed matrix coefficient
on both tensor indices. -/
theorem Calibrated.dualTensor_rotate {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Δ B : ℝ} {z : Spacing → Spacing} {D : Calibration} {X : Observable}
    (h : Calibrated ν Δ B z D) (c : Part) (hX : IsScalarProbe X)
    (ρ : Equiv.Perm (Fin 3)) (t : Fin 3 → Bool) :
    dualTensor D c (fun σ => X (σ ∘ signedPermutation ρ (direction ∘ t))) =
      cubeMatrix ρ t * dualTensor D c X * (cubeMatrix ρ t).transpose := by
  apply contraction_ext
  intro A
  rw [h.contraction_dualTensor c (hX.rotate ρ t), projectAlong_rotate, ← contraction_pullback,
    h.contraction_dualTensor c hX]

/-- Imposing a test on all cubic images is invariant under any initial
signed permutation. This also applies to a common truncation of an orbit. -/
theorem forall_signedPermutation_comp (σ : SpinConfiguration 2)
    (ρ : Equiv.Perm (Fin 3)) (t : Fin 3 → Bool) (p : SpinConfiguration 2 → Prop) :
    (∀ π s, p ((σ ∘ signedPermutation ρ (direction ∘ t)) ∘ signedPermutation π (direction ∘ s))) ↔
      ∀ π s, p (σ ∘ signedPermutation π (direction ∘ s)) := by
  simp only [Function.comp_assoc, right_comp]
  refine ⟨?_, fun h π s => h _ _⟩
  intro h π s
  let u : Signs := fun j => if t (ρ.symm j) then s (ρ.symm j) else !(s (ρ.symm j))
  have hu : rightSigns ρ u t = s := by
    funext i
    cases ht : t i <;> cases hs : s i <;> simp [rightSigns, u, ht, hs]
  simpa only [mul_assoc, inv_mul_cancel, mul_one, hu] using h (π * ρ⁻¹) u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
