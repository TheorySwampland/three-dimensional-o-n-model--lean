module

public import ONModel3D.StatisticalMechanics.Cylinder.Restriction.Retract
import Mathlib.Tactic

/-! Each irreducible stabilizer type appears at most once in the
internal representation. The proof includes the case when it
does not occur at all. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction

open scoped InnerProductSpace

open Representation

variable {N d : ℕ+} {R : Action N d} {V : Type} [AddCommGroup V] [Module ℂ V]
  {S : Representation ℂ (H N) V}

theorem unique_copy (hR : IsType R) (hS : S.IsIrreducible)
    {f : IntertwiningMap S (restrict R)} (hf : f ≠ 0)
    (g : IntertwiningMap S (restrict R)) : ∃ c : ℂ, c • f = g := by
  have hin := (IsIrreducible.injective_or_eq_zero f).resolve_right hf
  have : FiniteDimensional ℂ V := Module.Finite.of_injective f.toLinearMap hin
  obtain ⟨a,ha⟩ := IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2
    ((projection hR hin).comp g)
  refine ⟨a, IntertwiningMap.ext (LinearMap.ext fun x => ?_)⟩
  have he : a • x = projection hR hin (g x) := DFunLike.congr_fun ha x
  change a • f x = g x
  rw [← map_smul, he, recover]

theorem multiplicity_free (hR : IsType R) (hS : S.IsIrreducible) :
    Module.finrank ℂ (IntertwiningMap S (restrict R)) ≤ 1 := by
  by_cases h : ∃ f : IntertwiningMap S (restrict R), f ≠ 0
  · obtain ⟨f,hf⟩ := h
    exact finrank_le_one f (unique_copy hR hS hf)
  push Not at h
  exact finrank_le_one 0 fun g => ⟨0,by rw [smul_zero,h g]⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction
end
