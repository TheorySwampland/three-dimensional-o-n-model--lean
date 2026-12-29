module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Pattern

/-! Local matrix actions in full-plane coordinates. On the complement
of the region an operator acts as the identity on pattern labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Wave

open Matrix UniqueCFT.Entropy
open scoped Kronecker

theorem conjugate_reindex {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (e : A ≃ B) (x : Matrix B B ℂ) :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm).conjStarAlgEquiv
      (toEuclideanCLM (𝕜 := ℂ) (n := B) x) =
      toEuclideanCLM (𝕜 := ℂ) (n := A) (x.submatrix e e) := by
  apply ContinuousLinearMap.ext
  intro v
  ext a
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.piLpCongrLeft_symm,
    Equiv.symm_symm]
  change (x *ᵥ (v.ofLp ∘ e.symm)) (e a) = (x.submatrix e e *ᵥ v.ofLp) a
  rw [submatrix_mulVec_equiv]
  rfl

variable {α : Type*} [DecidableEq α] {s t U : Finset α}

def restrictBits (h : s ⊆ U) (p : Pattern U) : Pattern s :=
  fun i => p ⟨i, h i.property⟩

def rest (s : Finset α) (p : Pattern U) : Pattern (U \ s) :=
  restrictBits Finset.sdiff_subset p

def onRegion (h : s ⊆ U) (x : Matrix (Pattern s) (Pattern s) ℂ) :
    EuclideanSpace ℂ (Pattern U) →L[ℂ] EuclideanSpace ℂ (Pattern U) :=
  toEuclideanCLM (𝕜 := ℂ) (n := Pattern U)
    (Matrix.of fun p q => x (restrictBits h p) (restrictBits h q) *
      (1 : Matrix (Pattern (U \ s)) (Pattern (U \ s)) ℂ) (rest s p) (rest s q))

theorem rest_iff {u : Finset α} (hd : Disjoint s t) (ht : t ⊆ U) (hu : s ∪ t = u)
    (p q : Pattern U) :
    rest s p = rest s q ↔ restrictBits ht p = restrictBits ht q ∧ rest u p = rest u q := by
  subst u
  constructor
  · intro h
    constructor
    · funext i
      exact congrFun h ⟨i, Finset.mem_sdiff.mpr
        ⟨ht i.prop, Finset.disjoint_right.mp hd i.prop⟩⟩
    · funext i
      obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp i.prop
      exact congrFun h ⟨i, Finset.mem_sdiff.mpr
        ⟨hi, fun hs => hn (Finset.mem_union_left _ hs)⟩⟩
  · rintro ⟨h,k⟩
    funext i
    obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp i.prop
    by_cases hit : i.val ∈ t
    · exact congrFun h ⟨i,hit⟩
    · exact congrFun k ⟨i, Finset.mem_sdiff.mpr
        ⟨hi, fun hu => (Finset.mem_union.mp hu).elim hn hit⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Wave
end
