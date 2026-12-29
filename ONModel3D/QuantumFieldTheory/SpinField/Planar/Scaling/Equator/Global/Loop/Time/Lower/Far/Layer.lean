module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Far.Replacement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Surface.Complement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Surface.ComplementArray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Far.Assemble

/-! Move the finite annular replacement back to actual lattice coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Far

open Filter Matrix
open Light (Index Patch)
open Light.Wave
open scoped InnerProductSpace

variable {P Q : Patch} {p : Index} {δ ε : ℝ}

theorem on_of_remainder {S : Patch} {Z : Layer p →L[ℂ] Layer p}
    (hs : S.bits p = Patch.total p \ (P.bits p ∪ (P.remove Q).bits p))
    (h : ∃ z : Matrix (P.extra Q p) (P.extra Q p) ℂ, Z = onRegion Finset.sdiff_subset z) :
    OnAt S p Z := by
  change ∃ h : S.bits p ⊆ Patch.total p, ∃ z, Z = onRegion h z
  rw [hs]
  exact ⟨Finset.sdiff_subset,h⟩

theorem finite_layer (hp : P p.1 p.2.1 ∪ Q p.1 p.2.1 ⊆ Plane.layer p.2.1)
    (Y : Layer p →L[ℂ] Layer p)
    (hY : ∀ h : P.bits p ⊆ Patch.total p, ∀ X, Commute Y (onRegion h X))
    (hδ : 0 ≤ δ) (hI : P.cost Q p ≤ (δ^2/4)^2/27) (hε : 2*δ*‖Y‖ ≤ ε)
    {S : Patch} (hs : S.bits p = Patch.total p \ (P.bits p ∪ (P.remove Q).bits p)) :
    ∃ Z : Layer p →L[ℂ] Layer p, OnAt S p Z ∧ ‖Z‖ ≤ ‖Y‖ ∧
      ∀ h : P.bits p ⊆ Patch.total p, ∀ x,
        let X := onRegion h x
        let u := Light.Wave.state.val p
        ‖inner ℂ (X u) (Z u) - inner ℂ (X u) (Y u)‖ ≤ ε*‖X‖ := by
  let e := permute (P.disjoint_bits Q p) (P.fits Q hp)
  let Y' := e.conjStarAlgEquiv.symm Y
  let A := (P.array Q p)ᵀ.map Complex.ofReal
  let v := embed Aᵀ
  have he : e v = Light.Wave.state.val p := array_coords P Q p hp
  have heY : e.conjStarAlgEquiv Y' = Y := e.conjStarAlgEquiv.apply_symm_apply _
  have hw (h : P.bits p ⊆ Patch.total p) (X : Matrix (P.space p) (P.space p) ℂ) :
      e.conjStarAlgEquiv (west ((P.remove Q).space p) (P.extra Q p) X) = onRegion h X :=
    permute_west _ _ h X
  have hY' (X : Matrix (P.space p) (P.space p) ℂ) :
      Commute Y' (west ((P.remove Q).space p) (P.extra Q p) X) := by
    have hb := Finset.subset_union_left.trans (P.fits Q hp)
    have hh := hY hb X
    rw [← hw hb X] at hh
    have hh' := hh.map e.conjStarAlgEquiv.symm
    rwa [StarAlgEquiv.symm_apply_apply] at hh'
  obtain ⟨Z,hZ,hl,hr,hc⟩ := replacement A (P.joint Q p) (array_gram P Q p)
    (P.positive Q p) (P.normalized Q p) (array_norm P Q p) hδ hI Y' hY'
  have hn (X) : ‖e.conjStarAlgEquiv X‖ = ‖X‖ :=
    permute_conj_norm (P.disjoint_bits Q p) (P.fits Q hp) X
  have hnY : ‖Y'‖ = ‖Y‖ := by rw [← hn Y',heY]
  refine ⟨e.conjStarAlgEquiv Z,on_of_remainder hs
    (complement (P.disjoint_bits Q p) (P.fits Q hp) hl hr),
    (hn Z).le.trans (hZ.trans_eq hnY),?_⟩
  intro h x
  dsimp only
  rw [← hw h x,← he,← heY,hn]
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.inner_map_map]
  exact (hc x).trans (mul_le_mul_of_nonneg_right (hnY ▸ hε) (norm_nonneg _))

end Far

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
