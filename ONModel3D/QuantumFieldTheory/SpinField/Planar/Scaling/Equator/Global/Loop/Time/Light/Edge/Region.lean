module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Region
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom

/-! # The isometric algebra map for finite regions -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Matrix UniqueCFT.Entropy
open scoped Kronecker Matrix.Norms.L2Operator

private def tensorRight (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    Matrix A A ℂ →⋆ₐ[ℂ] Matrix (A × B) (A × B) ℂ where
  toFun M := M ⊗ₖ (1 : Matrix B B ℂ)
  map_one' := one_kronecker_one
  map_zero' := zero_kronecker _
  map_add' M N := add_kronecker M N _
  map_mul' M N := by rw [← mul_kronecker_mul, Matrix.one_mul]
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, smul_kronecker, one_kronecker_one]
  map_star' M := by rw [Wave.star_tensor, star_one]

private theorem tensorRight_injective (A B : Type*) [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (b : B) : Function.Injective (tensorRight A B) := by
  intro M N h
  ext p q
  have he := congrArg (fun T : Matrix (A × B) (A × B) ℂ => T (p, b) (q, b)) h
  change (M ⊗ₖ (1 : Matrix B B ℂ)) (p, b) (q, b) =
    (N ⊗ₖ (1 : Matrix B B ℂ)) (p, b) (q, b) at he
  simpa only [kronecker_apply, Matrix.one_apply_eq, mul_one] using he

variable {α : Type*} [DecidableEq α] {s t u : Finset α}

private def splitRegion (hs : s ⊆ u) :
    UniqueCFT.Entropy.Pattern u ≃ UniqueCFT.Entropy.Pattern s × UniqueCFT.Entropy.Pattern (u \ s) :=
  split disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hs)

/-- The ambient action places the local matrix on its region and the identity on
the complementary coordinates. -/
def regionHom (hs : s ⊆ u) : Matrix (UniqueCFT.Entropy.Pattern s) (UniqueCFT.Entropy.Pattern s) ℂ
    →⋆ₐ[ℂ] (EuclideanSpace ℂ (UniqueCFT.Entropy.Pattern u) →L[ℂ]
      EuclideanSpace ℂ (UniqueCFT.Entropy.Pattern u)) :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (splitRegion hs).symm).conjStarAlgEquiv.toStarAlgHom).comp
    ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := UniqueCFT.Entropy.Pattern s ×
      UniqueCFT.Entropy.Pattern (u \ s))).toStarAlgHom.comp (tensorRight _ _))

theorem regionHom_apply (hs : s ⊆ u)
    (M : Matrix (UniqueCFT.Entropy.Pattern s) (UniqueCFT.Entropy.Pattern s) ℂ) :
    regionHom hs M = Wave.onRegion hs M :=
  Wave.conjugate_reindex (splitRegion hs) (M ⊗ₖ (1 : Matrix
    (UniqueCFT.Entropy.Pattern (u \ s)) (UniqueCFT.Entropy.Pattern (u \ s)) ℂ))

theorem norm_onRegion (hs : s ⊆ u)
    (M : Matrix (UniqueCFT.Entropy.Pattern s) (UniqueCFT.Entropy.Pattern s) ℂ) :
    ‖Wave.onRegion hs M‖ = ‖M‖ := by
  rw [← regionHom_apply]
  refine NonUnitalStarAlgHom.norm_map (regionHom hs) ?_ M
  exact (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (splitRegion hs).symm).conjStarAlgEquiv.injective.comp
    (Matrix.toEuclideanCLM.injective.comp (tensorRight_injective _ _ (fun _ => false)))

/-- Extending through an intermediate region gives the same ambient action. -/
theorem onRegion_trans (hst : s ⊆ t) (htu : t ⊆ u)
    (M : Matrix (UniqueCFT.Entropy.Pattern s) (UniqueCFT.Entropy.Pattern s) ℂ) :
    Wave.onRegion htu
        ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := UniqueCFT.Entropy.Pattern t)).symm (Wave.onRegion hst M)) =
      Wave.onRegion (hst.trans htu) M := by
  simp only [Wave.onRegion, StarAlgEquiv.symm_apply_apply]
  congr 1
  ext p q
  have he : Wave.rest s p = Wave.rest s q ↔
      Wave.rest s (Wave.restrictBits htu p) = Wave.rest s (Wave.restrictBits htu q) ∧
        Wave.rest t p = Wave.rest t q :=
    Wave.rest_iff disjoint_sdiff_self_right (Finset.sdiff_subset.trans htu)
      (Finset.union_sdiff_of_subset hst) p q
  have hh (w : UniqueCFT.Entropy.Pattern u) :
      Wave.restrictBits hst (Wave.restrictBits htu w) = Wave.restrictBits (hst.trans htu) w := rfl
  simp only [Matrix.of_apply, Matrix.one_apply, he, hh]
  split_ifs <;> simp_all

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
