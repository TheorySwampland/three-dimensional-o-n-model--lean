module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Pullback
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Conjugate

/-! # Moving a test of the exterior through finite coordinate changes -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover

open Filter Ultra
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} {E F : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]
  {γ : ι → Type*} {U : Ultrafilter ι} {A : VonNeumannAlgebra H}

def Outside (U : Ultrafilter ι) (V : H →ₗᵢ[ℂ] Ultra.Space U E)
    (R : ∀ i, γ i → E i →L[ℂ] E i) (A : VonNeumannAlgebra H) : Prop :=
  ∀ Y : operators E, (∀ᶠ i in U, ∀ a, Commute (Y.val i) (R i a)) →
    pullback V (operator U Y) ∈ A.commutant

def view (c : Wave.Chart U E F) (V : H →ₗᵢ[ℂ] Ultra.Space U F) :
    H →ₗᵢ[ℂ] Ultra.Space U E :=
  c.unitary.symm.toLinearIsometry.comp V

omit [CompleteSpace H] in
theorem unitary_view (c : Wave.Chart U E F) (V : H →ₗᵢ[ℂ] Ultra.Space U F) (x : H) :
    c.unitary (view c V x) = V x :=
  c.unitary.apply_symm_apply _

theorem pullback_lift (c : Wave.Chart U E F) (V : H →ₗᵢ[ℂ] Ultra.Space U F)
    (Y : operators E) :
    pullback (view c V) (operator U Y) = pullback V (operator U (c.lift Y)) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [pullback_inner,pullback_inner,← c.unitary.inner_map_map,← c.operator_lift,
    unitary_view,unitary_view]

theorem Outside.transport {V : H →ₗᵢ[ℂ] Ultra.Space U F} {R : ∀ i, γ i → F i →L[ℂ] F i}
    (h : Outside U V R A) (c : Wave.Chart U E F) (S : ∀ i, γ i → E i →L[ℂ] E i)
    (ht : ∀ᶠ i in U, ∀ hi : c.good i, ∀ a x,
      R i a (c.iso i hi x) = c.iso i hi (S i a x)) :
    Outside U (view c V) S A := by
  intro Y hy
  rw [pullback_lift]
  apply h
  filter_upwards [c.large,ht,hy] with i hi hit hiy a
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := (c.iso i hi).surjective y
  change (c.lift Y).val i (R i a (c.iso i hi x)) = R i a ((c.lift Y).val i (c.iso i hi x))
  rw [hit hi,c.lift_apply _ hi,c.lift_apply _ hi,hit hi]
  exact congrArg (c.iso i hi) (congrArg (fun L : E i →L[ℂ] E i => L x) (hiy a).eq)

theorem transport_action (c : Wave.Chart U E F) (V : H →ₗᵢ[ℂ] Ultra.Space U F)
    (Y : operators E) {a : H →L[ℂ] H} {x : H}
    (h : operator U Y (view c V x) = view c V (a x) ∧
      star (operator U Y) (view c V x) = view c V (star a x)) :
    operator U (c.lift Y) (V x) = V (a x) ∧
      star (operator U (c.lift Y)) (V x) = V (star a x) := by
  have he := c.operator_lift Y (view c V x)
  have hs := c.star_operator_lift Y (view c V x)
  rw [h.1,unitary_view,unitary_view] at he
  rw [h.2,unitary_view,unitary_view] at hs
  exact ⟨he,hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover
end
