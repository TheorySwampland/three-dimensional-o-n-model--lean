module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.HalfInput

/-! A conjugation acting letterwise on vacuum words preserves the Hermitian trials. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical Critical.Reconstruction QFTInfra.Foundation QFTInfra.WightmanAxiom Set Complex
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Projection (Reverses leg field trials)
open Projection.Inversion (region turn turn_plane turn_time)
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {θ : Conjugation E}
    {R : SchwartzMap (Point 2) ℂ → SchwartzMap (Point 2) ℂ}
    (hR : ∀ f y, R f y = conj (f (timeMirror y)))
    (hword : ∀ w, θ.act (J.vector w) = J.vector (w.map fun a => (a.1, R a.2)))

include hR hword in
theorem reverses_of_reflected_words : Reverses J θ := by
  intro f g _ hfg
  have he : R (JointField.complexify f) = JointField.complexify g := by
    apply SchwartzMap.ext
    intro y
    rw [hR]
    change conj (f (timeMirror y) : ℂ) = (g y : ℂ)
    rw [conj_ofReal, hfg]
  have hv := hword [(0, JointField.complexify f)]
  simp only [List.map_singleton] at hv
  rw [he] at hv
  simpa only [JointField.vector, JointField.word, List.map_singleton,
    List.prod_singleton, leg, field] using hv

include hR hword in
theorem trial_mem_of_reflected_words {D : Set (Point 2)} (hD : MapsTo timeMirror D D) :
    ∀ y ∈ trials J D, θ.act y ∈ trials J D := by
  let r (a : JointField.Letter 2 (Fin 2)) := (a.1, R a.2)
  have hsupport (f : SchwartzMap (Point 2) ℂ) :
      tsupport ⇑(R f) = timeMirror '' tsupport ⇑f := by
    have he : Function.support ⇑(R f) = Function.support (⇑f ∘ timeMirror.toHomeomorph) := by
      ext z
      simp [Function.mem_support, hR]
    change closure (Function.support ⇑(R f)) = _
    rw [he]
    change tsupport (⇑f ∘ timeMirror.toHomeomorph) = _
    rw [tsupport_comp_eq_preimage]
    ext y
    constructor
    · intro hy
      exact ⟨timeMirror y, hy, timeMirror_involutive y⟩
    · rintro ⟨z,hz,rfl⟩
      change timeMirror (timeMirror z) ∈ tsupport ⇑f
      rwa [timeMirror_involutive]
  have hcomm (f : SchwartzMap (Point 2) ℂ) :
      R (JointField.conjugate f) = JointField.conjugate (R f) := by
    apply SchwartzMap.ext
    intro y
    change R (JointField.conjugate f) y = conj (R f y)
    rw [hR, hR]
    rfl
  rintro _ ⟨w,hw,c,rfl⟩
  have hlocal : JointField.IsLocalWord D (w.map r) := by
    rintro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    obtain ⟨hc,hs⟩ := hw a ha
    change IsCompact (tsupport ⇑(R a.2)) ∧ tsupport ⇑(R a.2) ⊆ D
    rw [hsupport]
    exact ⟨hc.isCompact.image timeMirror.continuous, image_subset_iff.mpr (fun _ h => hD (hs h))⟩
  have hstar : J.starWord (w.map r) = (J.starWord w).map r := by
    simp only [JointField.starWord, ← List.map_reverse, List.map_map, Function.comp_def, r, hcomm]
  rw [map_add, map_smulₛₗ, map_smulₛₗ, hword, hword, ← hstar]
  exact ⟨w.map r, hlocal, conj c, by simp [r]⟩

include hR hword in
theorem trial_reflection_of_words : ∀ y ∈ trials J region, θ.act y ∈ trials J region := by
  refine trial_mem_of_reflected_words hR hword ?_
  intro x hx
  change |turn false x 0| + ‖Projection.Inversion.plane (turn false x)‖ < 1
  rw [turn_time, turn_plane]
  exact hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
