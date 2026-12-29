module

public import UniqueCFT.Geometry.Wedge.Conjugate
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.Artinian.Module

/-! # Common eigenvectors for commuting comparison motions -/

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open UniqueCFT.Geometry.Wedge
open Module.End

/-- A commuting family of motions has a common eigenvector in every
nonzero finite-dimensional invariant subspace. -/
theorem common {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Subgroup (Motion H)) (hd : ∀ u v : D, Commute u.val v.val)
    (E : Submodule ℂ H) [FiniteDimensional ℂ E] (he : E ≠ ⊥)
    (hi : ∀ u : D, ∀ x ∈ E, u.val x ∈ E) :
    ∃ x ∈ E, x ≠ 0 ∧ ∀ u : D, ∃ z : ℂ, u.val x = z • x := by
  let T (u : D) : Module.End ℂ E := u.val.toLinearEquiv.toLinearMap.restrict (hi u)
  have hT (u v : D) : Commute (T u) (T v) := by
    change T u * T v = T v * T u
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun A : Motion H => A (x : H)) (hd u v).eq
  let invariant : Set (Submodule ℂ E) :=
    {F | F ≠ ⊥ ∧ ∀ u : D, ∀ x ∈ F, T u x ∈ F}
  have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr he
  obtain ⟨F, ⟨hF, hInv⟩, hmin⟩ := wellFounded_lt.has_min invariant
    ⟨⊤, top_ne_bot, fun _ _ _ => Submodule.mem_top⟩
  let S (u : D) : Module.End ℂ F := (T u).restrict (hInv u)
  have hS (u v : D) : Commute (S u) (S v) := by
    change S u * S v = S v * S u
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (hT u v).eq (x : E)
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hF
  refine ⟨(x : H), x.property, fun h => hx₀ (Subtype.ext h), ?_⟩
  intro u
  have : Nontrivial F := Submodule.nontrivial_iff_ne_bot.mpr hF
  obtain ⟨z, hz⟩ := (S u).exists_eigenvalue
  let G := (S u).eigenspace z
  let K := G.map F.subtype
  have hK : K ∈ invariant := by
    constructor
    · obtain ⟨y, hy, hy₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
      intro h
      have hmem : F.subtype y ∈ K := Submodule.mem_map_of_mem hy
      rw [h, Submodule.mem_bot] at hmem
      exact hy₀ (Subtype.ext hmem)
    · intro v y hy
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hy
      exact ⟨S v w, mapsTo_genEigenspace_of_comm (hS u v) z 1 hw, rfl⟩
  have hk : K = F := eq_of_le_of_not_lt (F.map_subtype_le G) (hmin K hK)
  have hxK : x ∈ K := hk.symm ▸ hx
  obtain ⟨y, hy, hxy⟩ := Submodule.mem_map.mp hxK
  have h := congrArg (fun w : F => ((w : E) : H)) (mem_eigenspace_iff.mp hy)
  refine ⟨z, ?_⟩
  change u.val ((F.subtype y : E) : H) = z • ((F.subtype y : E) : H) at h
  simpa only [hxy] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
