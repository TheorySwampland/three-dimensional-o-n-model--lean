module

public import ONModel3D.StatisticalMechanics.Cylinder.Degree.Tensor
import Mathlib.Tactic

/-! An occurrence in one tensor power is a nonzero equivariant linear
map. For an irreducible source the map is automatically injective. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Degree

open Finset

variable {N d : ℕ+} {J : Type} {R : Action N d}

def Occurs (R : Action N d) (n : ℕ) : Prop :=
  ∃ F : Carrier d →ₗ[ℂ] Tensor N (Fin n), Function.Injective F ∧
    ∀ g v, F (R g v) = rotate g (F v)

theorem Occurs.degreeLE {n : ℕ} (h : Occurs R n) {b : ℝ} (hb : (n:ℝ) ≤ b) :
    DegreeLE R b :=
  ⟨n,hb,h⟩

variable [Fintype J] [DecidableEq J]

theorem injective (hR : IsType R) {F : Carrier d →ₗ[ℂ] Tensor N J}
    (he : ∀ g v, F (R g v) = rotate g (F v)) (hf : F ≠ 0) : Function.Injective F := by
  have := hR.1
  let A := LinearMap.intertwiningMap_of_isIntertwiningMap R (representation N J) F he
  exact (Representation.IsIrreducible.injective_or_eq_zero A).resolve_right fun hz =>
    hf (congrArg Representation.IntertwiningMap.toLinearMap hz)

theorem zero_or_injective (hR : IsType R) {F : Carrier d →ₗ[ℂ] Tensor N J}
    (he : ∀ g v, F (R g v) = rotate g (F v)) :
    F = 0 ∨ Function.Injective F := by
  by_cases hz : F = 0
  · exact Or.inl hz
  exact Or.inr (injective hR he hz)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Degree
end
