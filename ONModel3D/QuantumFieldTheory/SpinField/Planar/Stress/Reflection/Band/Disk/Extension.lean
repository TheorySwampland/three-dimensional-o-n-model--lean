module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Disk.Monomial

/-! # Uniform extension of the two disk integrals -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

open MeasureTheory StatisticalMechanics

namespace Disk

private def algebra : Subalgebra ℝ C(Square, ℝ) := Algebra.adjoin ℝ {X, Y}

private theorem separates : algebra.SeparatesPoints := by
  intro p q hpq
  by_cases h : p.1.val = q.1.val
  · refine ⟨_, ⟨Y, Algebra.subset_adjoin (by simp), rfl⟩, ?_⟩
    exact fun he => hpq (Prod.ext (Subtype.ext h) (Subtype.ext he))
  · exact ⟨_, ⟨X, Algebra.subset_adjoin (by simp), rfl⟩, h⟩

variable (L : C(Square, ℝ) →L[ℝ] ℝ)

private def Good (z : C(Square, ℝ)) : Prop := ∀ n m : ℕ, L (z * (X^n * Y^m)) = 0

private theorem good_mul {F : C(Square, ℝ)} (h : F ∈ algebra) :
    ∀ z, Good L z → Good L (F * z) := by
  refine Algebra.adjoin_induction (p := fun p _ => ∀ z, Good L z → Good L (p * z))
    ?_ ?_ ?_ ?_ h
  · intro g hg z hz n m
    rcases Set.mem_insert_iff.mp hg with rfl | hY
    · convert hz (n+1) m using 2
      ring
    · obtain rfl := Set.mem_singleton_iff.mp hY
      convert hz n (m+1) using 2
      ring
  · intro c z hz n m
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc,
      map_smul, hz n m, smul_zero]
  · intro F G _ _ hF hG z hz n m
    rw [add_mul, add_mul, map_add, hF z hz n m, hG z hz n m, add_zero]
  · intro F G _ _ hF hG z hz
    rw [mul_assoc]
    exact hF _ (hG z hz)

theorem equality {i j : Fin 2} (hij : i ≠ j) (F : C(Square, ℝ)) :
    horizontal i j F = radial i j F := by
  let L := horizontal i j - radial i j
  have h₀ : Good L 1 := by
    intro n m
    simp only [one_mul, L, sub_apply, monomial hij, sub_self]
  have hcl : F ∈ closure (algebra : Set C(Square, ℝ)) :=
    ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints algebra separates F
  have hz : L F = 0 := by
    refine closure_minimal (s := (algebra : Set C(Square, ℝ)))
      (t := {g | L g = 0}) ?_ (isClosed_eq L.continuous continuous_const) hcl
    intro g hg
    simpa only [mul_one, pow_zero, Set.mem_ofPred_eq] using good_mul L hg 1 h₀ 0 0
  exact sub_eq_zero.mp hz

end Disk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band
end
