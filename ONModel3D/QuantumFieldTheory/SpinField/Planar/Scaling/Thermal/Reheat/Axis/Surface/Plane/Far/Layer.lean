module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Far.Layer

/-! Finite replacement of one thermal wave layer and assembly of
the replacements into uniformly bounded operator sequences. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Far

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Length (Band)
open scoped Topology InnerProductSpace


variable (χ : ℕ → Band)

open Matrix UniqueCFT.Entropy
open Lower.Far (OnAt replacement on_of_remainder complement permute_conj_norm)

theorem array_gram (A B : Patch) (p : Index) :
    let F := (Surface.Patch.array χ A B p)ᵀ.map Complex.ofReal
    Fᴴ * F = (Surface.Patch.joint χ A B p).map Complex.ofReal := by
  dsimp only
  ext i j
  simp only [Surface.Patch.joint_eq_array χ A B p, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, Complex.ofReal_sum, Complex.ofReal_mul, Complex.star_def,
    Complex.conj_ofReal]

theorem array_norm (A B : Patch) (p : Index) :
    ‖Wave.embed ((Surface.Patch.array χ A B p).map Complex.ofReal)‖ = 1 :=
  Wave.norm_embed _ (Surface.Patch.array_trace χ A B p)

theorem array_coords (A B : Patch) (p : Index)
    (h : A p.1 p.2.1 ∪ B p.1 p.2.1 ⊆ Equator.Plane.layer p.2.1) :
    Wave.permute (A.disjoint_bits B p) (A.fits B h)
      (Wave.embed ((Surface.Patch.array χ A B p).map Complex.ofReal)) = (state χ).val p :=
  Wave.permute_array _ _ _

section

open Wave
variable {P Q : Patch} {p : Index} {δ ε : ℝ}

theorem finite_layer (hp : P p.1 p.2.1 ∪ Q p.1 p.2.1 ⊆ Equator.Plane.layer p.2.1)
    (Y : Layer p →L[ℂ] Layer p)
    (hY : ∀ h : P.bits p ⊆ Light.Patch.total p, ∀ X, Commute Y (onRegion h X))
    (hδ : 0 ≤ δ) (hI : Surface.Patch.cost χ P Q p ≤ (δ^2/4)^2/27) (hε : 2*δ*‖Y‖ ≤ ε)
    {S : Patch} (hs : S.bits p = Light.Patch.total p \ (P.bits p ∪ (P.remove Q).bits p)) :
    ∃ Z : Layer p →L[ℂ] Layer p, OnAt S p Z ∧ ‖Z‖ ≤ ‖Y‖ ∧
      ∀ h : P.bits p ⊆ Light.Patch.total p, ∀ x,
        let X := onRegion h x
        let u := (state χ).val p
        ‖inner ℂ (X u) (Z u) - inner ℂ (X u) (Y u)‖ ≤ ε*‖X‖ := by
  let e := permute (P.disjoint_bits Q p) (P.fits Q hp)
  let Y' := e.conjStarAlgEquiv.symm Y
  let A := (Surface.Patch.array χ P Q p)ᵀ.map Complex.ofReal
  let v := Wave.embed Aᵀ
  have he : e v = (state χ).val p := array_coords χ P Q p hp
  have heY : e.conjStarAlgEquiv Y' = Y := e.conjStarAlgEquiv.apply_symm_apply _
  have hw (h : P.bits p ⊆ Light.Patch.total p) (X : Matrix (P.space p) (P.space p) ℂ) :
      e.conjStarAlgEquiv (west ((P.remove Q).space p) (P.extra Q p) X) = onRegion h X :=
    permute_west _ _ h X
  have hY' (X : Matrix (P.space p) (P.space p) ℂ) :
      Commute Y' (west ((P.remove Q).space p) (P.extra Q p) X) := by
    have hb := Finset.subset_union_left.trans (P.fits Q hp)
    have hh := hY hb X
    rw [← hw hb X] at hh
    have hh' := hh.map e.conjStarAlgEquiv.symm
    rwa [StarAlgEquiv.symm_apply_apply] at hh'
  obtain ⟨Z,hZ,hl,hr,hc⟩ := replacement A (Surface.Patch.joint χ P Q p) (array_gram χ P Q p)
    (Surface.Patch.positive χ P Q p) (Surface.Patch.normalized χ P Q p) (array_norm χ P Q p) hδ hI Y' hY'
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

end

open Ultra Wave

theorem assemble {P Q : Patch} {V : Ultrafilter Index} {Y : operators Layer} {L ε : ℝ}
    (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (h : ∀ᶠ p in V, ∃ Z : Layer p →L[ℂ] Layer p, OnAt Q p Z ∧ ‖Z‖ ≤ L ∧
      ∀ hp : P.bits p ⊆ Light.Patch.total p, ∀ x,
        let X := onRegion hp x
        let u := (state χ).val p
        ‖inner ℂ (X u) (Z u) - inner ℂ (X u) (Y.val p u)‖ ≤ ε*‖X‖) :
    ∃ Z : operators Layer, On V Q Z ∧ ‖operator V Z‖ ≤ L ∧
      ∀ X : operators Layer, On V P X → ∀ C : ℝ, (∀ p, ‖X.val p‖ ≤ C) →
        ‖inner ℂ (operator V X (vector V (state χ))) (operator V Z (vector V (state χ))) -
          inner ℂ (operator V X (vector V (state χ))) (operator V Y (vector V (state χ)))‖ ≤ ε*C := by
  classical
  let Good (p : Index) (Z : Layer p →L[ℂ] Layer p) : Prop := OnAt Q p Z ∧ ‖Z‖ ≤ L ∧
    ∀ hp : P.bits p ⊆ Light.Patch.total p, ∀ x,
      let X := onRegion hp x
      let u := (state χ).val p
      ‖inner ℂ (X u) (Z u) - inner ℂ (X u) (Y.val p u)‖ ≤ ε*‖X‖
  change ∀ᶠ p in V, ∃ Z, Good p Z at h
  let z (p : Index) : Layer p →L[ℂ] Layer p := if hp : ∃ Z, Good p Z then hp.choose else 0
  have hz (p : Index) : ‖z p‖ ≤ L := by
    by_cases hp : ∃ Z, Good p Z
    · simpa only [z,dite_eq_left hp] using hp.choose_spec.2.1
    · simpa only [z,dite_eq_right hp,norm_zero] using hL
  have hg : ∀ᶠ p in V, Good p (z p) := by
    filter_upwards [h] with p hp
    simpa only [z,dite_eq_left hp] using hp.choose_spec
  let Z : operators Layer := ⟨z,L,hz⟩
  refine ⟨Z,hg.mono (fun _ hp => hp.1),norm_operator V hL (.of_forall hz),?_⟩
  intro X hX C hC
  rw [operator_vector,operator_vector,operator_vector]
  apply le_of_tendsto (((inner_vector V (act X (state χ)) (act Z (state χ))).sub
    (inner_vector V (act X (state χ)) (act Y (state χ)))).norm)
  filter_upwards [hg,hX] with p hp hx
  obtain ⟨hfit,x,he⟩ := hx
  change ‖inner ℂ (X.val p ((state χ).val p)) (z p ((state χ).val p)) -
      inner ℂ (X.val p ((state χ).val p)) (Y.val p ((state χ).val p))‖ ≤ ε*C
  rw [he]
  exact (hp.2.2 hfit x).trans (mul_le_mul_of_nonneg_left (he ▸ hC p) hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Far
end
