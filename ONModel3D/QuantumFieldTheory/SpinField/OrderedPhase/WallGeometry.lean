module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wall
public import MaximalCorrelation.Axis

/-! Signed coordinate permutations preserve the lattice bonds and the
centered cubes. The basic plane reflections are affine maps with these
linear parts, using the reflection conventions of MaximalCorrelation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wall

open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation
  (signedPermutation signedPermutation_isometry axisReflection diagonalReflection Normal)

section Signed

variable (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)

include hε in
theorem signedPermutation_bijective : Function.Bijective (signedPermutation π ε) := by
  refine ⟨(signedPermutation_isometry π ε hε).injective,fun y => ?_⟩
  refine ⟨fun j => ε (π.symm j) * y (π.symm j),?_⟩
  funext i
  rcases hε i with h | h <;> simp [signedPermutation,h]

include hε in
theorem signedPermutation_stable (r : ℕ) : Stable (signedPermutation π ε) (box r) := by
  intro x
  have h (i : Fin 3) : signedPermutation π ε x i ∈ Finset.Icc (-(r : ℤ)) r ↔
      x (π i) ∈ Finset.Icc (-(r : ℤ)) r := by
    rcases hε i with hi | hi <;> simp [signedPermutation,hi]
    omega
  simp only [box,Fintype.mem_piFinset,h]
  constructor
  · intro hx i
    simpa using hx (π.symm i)
  · exact fun hx i => hx (π i)

include hε in
theorem signedPermutation_mapsBonds : MapsBonds (signedPermutation π ε) := by
  rintro ⟨x,i⟩
  have he (j : Fin 3) : π j = i ↔ j = π.symm i := (Equiv.eq_symm_apply π).symm
  rcases hε (π.symm i) with h | h
  · refine ⟨(signedPermutation π ε x,π.symm i),Or.inl ⟨rfl,?_⟩⟩
    funext j
    by_cases hj : j = π.symm i <;> simp [target,signedPermutation,he,hj,h]
  · refine ⟨(signedPermutation π ε (target (x,i)),π.symm i),Or.inr ⟨?_,rfl⟩⟩
    funext j
    by_cases hj : j = π.symm i <;> simp [target,signedPermutation,he,hj,h]

end Signed

theorem MapsBonds.add_left {θ : Site → Site} (h : MapsBonds θ) (a : Site) :
    MapsBonds (fun x => a + θ x) := by
  intro e
  obtain ⟨d,hd⟩ := h e
  refine ⟨(a+d.1,d.2),?_⟩
  dsimp only
  rcases hd with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · left
    rw [h₁,h₂]
    simp [target,add_assoc]
  · right
    rw [h₁,h₂]
    simp [target,add_assoc]

theorem axisReflection_mapsBonds (i : Fin 3) (k : ℤ) : MapsBonds (axisReflection i k) := by
  have he : axisReflection i k = fun x => Pi.single i k +
      signedPermutation (Equiv.refl _) (Critical.axisSign i) x := by
    funext x j
    by_cases h : j = i <;>
      simp [axisReflection,signedPermutation,Critical.axisSign,h,sub_eq_add_neg]
  rw [he]
  exact (signedPermutation_mapsBonds _ _ (Critical.axisSign_unit i)).add_left _

theorem diagonalReflection_mapsBonds (i j : Fin 3) (hij : i ≠ j) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) : MapsBonds (diagonalReflection i j ε 0) := by
  let s (l : Fin 3) : ℤ := if l = i ∨ l = j then -ε else 1
  have hs (l) : s l = 1 ∨ s l = -1 := by
    rcases hε with rfl | rfl <;> unfold s <;> split <;> simp
  have he : diagonalReflection i j ε 0 = signedPermutation (Equiv.swap i j) s := by
    funext x l
    by_cases hi : l = i
    · subst l
      simp [diagonalReflection,signedPermutation,s]
    by_cases hj : l = j
    · subst l
      simp [diagonalReflection,signedPermutation,s,hij.symm]
    · simp [diagonalReflection,signedPermutation,s,hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [he]
  exact signedPermutation_mapsBonds _ _ hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wall
end
