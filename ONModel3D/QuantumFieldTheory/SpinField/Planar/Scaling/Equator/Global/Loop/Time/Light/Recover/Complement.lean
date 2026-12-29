module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Region
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # The commutant of a finite region acts on its complement -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover

open Matrix UniqueCFT.Entropy
open scoped Kronecker

private theorem matrix_complement {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (a₀ : A) (M : Matrix (A × B) (A × B) ℂ)
    (h : ∀ X : Matrix A A ℂ, Commute M (X ⊗ₖ (1 : Matrix B B ℂ))) :
    ∃ Z : Matrix B B ℂ, M = (1 : Matrix A A ℂ) ⊗ₖ Z := by
  have entry (a b d : A) (p q : B) :
      M (b, p) (d, q) = if b = d then M (a, p) (a, q) else 0 := by
    have he := congrFun (congrFun (h (single a b 1)).eq (a, p)) (d, q)
    by_cases hb : b = d <;>
      simpa [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.single_apply,
        Matrix.one_apply, hb, mul_ite, ite_mul] using he.symm
  refine ⟨Matrix.of fun p q => M (a₀, p) (a₀, q), ?_⟩
  ext ⟨a, p⟩ ⟨b, q⟩
  simpa only [kronecker_apply, Matrix.one_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    using entry a₀ a b p q

private theorem rest_complement_iff {α : Type*} [DecidableEq α] {s U : Finset α}
    (hs : s ⊆ U) (p q : Pattern U) :
    Wave.rest (U \ s) p = Wave.rest (U \ s) q ↔
      Wave.restrictBits hs p = Wave.restrictBits hs q := by
  constructor
  · intro h
    funext k
    exact congrFun h ⟨k, Finset.mem_sdiff.mpr
      ⟨hs k.prop, fun hk => (Finset.mem_sdiff.mp hk).2 k.prop⟩⟩
  · intro h
    funext k
    obtain ⟨hk, hn⟩ := Finset.mem_sdiff.mp k.prop
    have hk' : k.val ∈ s := by
      by_contra hs'
      exact hn (Finset.mem_sdiff.mpr ⟨hk, hs'⟩)
    exact congrFun h ⟨k, hk'⟩

theorem complement {α : Type*} [DecidableEq α] {s U : Finset α} (hs : s ⊆ U)
    (Y : EuclideanSpace ℂ (Pattern U) →L[ℂ] EuclideanSpace ℂ (Pattern U))
    (h : ∀ X : Matrix (Pattern s) (Pattern s) ℂ, Commute Y (Wave.onRegion hs X)) :
    ∃ Z : Matrix (Pattern (U \ s)) (Pattern (U \ s)) ℂ,
      Y = Wave.onRegion Finset.sdiff_subset Z := by
  let e : Pattern U ≃ Pattern s × Pattern (U \ s) :=
    split disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hs)
  let E := Matrix.toEuclideanCLM (n := Pattern U) (𝕜 := ℂ)
  let F := Matrix.reindexRingEquiv ℂ e
  let M := F (E.symm Y)
  have hL (X : Matrix (Pattern s) (Pattern s) ℂ) :
      F (E.symm (Wave.onRegion hs X)) = X ⊗ₖ (1 : Matrix (Pattern (U \ s)) (Pattern (U \ s)) ℂ) := by
    unfold Wave.onRegion
    change F (E.symm (E _)) = _
    rw [StarAlgEquiv.symm_apply_apply]
    ext ⟨p, a⟩ ⟨q, b⟩
    change X (e (e.symm (p, a))).1 (e (e.symm (q, b))).1 *
      (1 : Matrix (Pattern (U \ s)) (Pattern (U \ s)) ℂ)
        (e (e.symm (p, a))).2 (e (e.symm (q, b))).2 = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  have hM (X : Matrix (Pattern s) (Pattern s) ℂ) :
      Commute M (X ⊗ₖ (1 : Matrix (Pattern (U \ s)) (Pattern (U \ s)) ℂ)) := by
    have he := ((h X).map E.symm).map F
    rwa [hL X] at he
  obtain ⟨Z, hZ⟩ := matrix_complement (fun _ : ↥s => false) M hM
  refine ⟨Z, E.symm.injective (F.injective ?_)⟩
  change M = F (E.symm (Wave.onRegion Finset.sdiff_subset Z))
  unfold Wave.onRegion
  change M = F (E.symm (E _))
  rw [hZ, StarAlgEquiv.symm_apply_apply]
  ext ⟨p, a⟩ ⟨q, b⟩
  change (1 : Matrix (Pattern s) (Pattern s) ℂ) p q * Z a b =
    Z (e (e.symm (p, a))).2 (e (e.symm (q, b))).2 *
      (1 : Matrix (Pattern (U \ (U \ s))) (Pattern (U \ (U \ s))) ℂ)
        (Wave.rest (U \ s) (e.symm (p, a))) (Wave.rest (U \ s) (e.symm (q, b)))
  have hfst (z : Pattern U) : Wave.restrictBits hs z = (e z).1 := rfl
  simp only [Matrix.one_apply, rest_complement_iff hs, hfst, Equiv.apply_symm_apply]
  exact mul_comm _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover
end
