module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Compress
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Complement

/-! # Commuting operators compressed to a vacuum sector -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover

open Filter Matrix
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem pullback_commute {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (V : H →ₗᵢ[ℂ] E) {X Y : E →L[ℂ] E} {a : H →L[ℂ] H} (h : Commute X Y)
    (ha : ∀ x, X (V x) = V (a x)) (hb : ∀ x, star X (V x) = V (star a x)) :
    Commute a (pullback V Y) := by
  show a * pullback V Y = pullback V Y * a
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  change inner ℂ x (a (pullback V Y y)) = inner ℂ x (pullback V Y (a y))
  rw [← ContinuousLinearMap.adjoint_inner_left a,← ContinuousLinearMap.star_eq_adjoint,
    pullback_inner,pullback_inner,← hb x,← ha y,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]
  exact congrArg (fun T : E →L[ℂ] E => inner ℂ (V x) (T (V y))) h.eq

section Regular

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  (D : Ultra.Flow E) (U : Ultrafilter ι) (V : H →ₗᵢ[ℂ] D.regular U)

def into : H →ₗᵢ[ℂ] Ultra.Space U E := (D.regular U).subtypeₗᵢ.comp V

theorem pullback_compress (Y : Ultra.operators E) :
    pullback (into D U V) (Ultra.operator U Y) = pullback V (D.compress U Y) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [pullback_inner,pullback_inner,D.compress_apply,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rfl

end Regular

def outside (P : Patch) : Patch := fun i n => Equator.Plane.layer n \ P i n

theorem remote_on {U : Ultrafilter Index} {P : Patch} {Y : Ultra.operators Wave.Layer}
    (h : Remote U P Y) (hp : ∀ᶠ p in U, P.bits p ⊆ Patch.total p) : Wave.On U (outside P) Y := by
  unfold Remote at h
  unfold Wave.On
  filter_upwards [h,hp] with p hY hs
  have he : (outside P).bits p = Patch.total p \ P.bits p := Equator.Plane.block_sdiff _ _ _
  change ∃ ht : (outside P).bits p ⊆ Patch.total p,
    ∃ Z : Matrix (UniqueCFT.Entropy.Pattern ((outside P).bits p))
      (UniqueCFT.Entropy.Pattern ((outside P).bits p)) ℂ,
      Y.val p = Wave.onRegion ht Z
  rw [he]
  obtain ⟨Z,hZ⟩ := complement hs (Y.val p) (hY hs)
  exact ⟨Finset.sdiff_subset,Z,hZ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover
end
