module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Section

/-! Lift spatial translation covariance on open regions to the full translation action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Surface

open Set
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane time position develop plane_develop isOpen_develop)
open UniqueCFT.Entropy
open UniqueCFT.Entropy.PulseWord.Algebra (Apart)
open UniqueCFT.GNS.Spectrum.Completion (Generated)
open UniqueCFT.Modular.Table (translation)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {T : Translation H}
    {U V : Set Point} {A B : VonNeumannAlgebra H}

omit [CompleteSpace H] in
theorem translation_add (T : Translation H) (p q : Point) :
    translation T (p+q) = translation T p * translation T q := by
  ext x
  change T.op (p+q) x = (T.op p * T.op q) x
  rw [T.add]

/-- Physical spatial translations act by translation of the support. -/
def Spatial (T : Translation H) (M : Set ℂ → VonNeumannAlgebra H) : Prop :=
  ∀ (y : ℂ) (D : Set ℂ), IsOpen D →
    conjugate (translation T (plane y)) (M ((· + y) ⁻¹' D)) = M D

theorem stage_shift (h : Spatial T M) (s r : ℝ) (y : ℂ) (hu : IsOpen U) :
    conjugate (translation T (slice r y))
      (stage T M s (sectionAt s (shifted (slice r y) U))) =
    stage T M (s+r) (sectionAt (s+r) U) := by
  rw [stage,stage,section_shift,← conjugate_mul,← translation_add,add_comm,slice_add,zero_add]
  have he : slice (s+r) y = slice (s+r) 0 + plane y := by
    rw [← slice_zero,slice_add,add_zero,zero_add]
  rw [he,translation_add,conjugate_mul,h y _ (section_open _ hu)]

theorem conjugate_field_le {e : Motion H} :
    conjugate e (field T M U) ≤ B ↔
      ∀ s, conjugate e (stage T M s (sectionAt s U)) ≤ B := by
  simp only [conjugate_le,field_le]

theorem Spatial.field_shift (h : Spatial T M) (p : Point) (hu : IsOpen U) :
    conjugate (translation T p) (field T M (shifted p U)) = field T M U := by
  obtain ⟨r,y,rfl⟩ : ∃ r y, slice r y = p := ⟨_,_,slice_eq p⟩
  refine le_antisymm (conjugate_field_le.mpr ?_) (field_le.mpr ?_)
  · intro s
    rw [stage_shift h s r y hu]
    exact stage_le T M _ U
  · intro s
    have he := stage_shift h (s-r) r y hu
    rw [sub_add_cancel] at he
    exact he.ge.trans (conjugate_mono _ (stage_le T M _ _))

/-- Only open sets matter for the local net. For arbitrary subsets take their interior. -/
def openNet (N : Net H) : Net H where
  alg S := N.alg (interior S)
  mono := fun _ _ h => N.mono (interior_mono h)
  generate S B ho h := by
    rw [ho.interior_eq]
    apply N.generate S B ho
    intro p hp
    obtain ⟨U,hu,hp',hU⟩ := h p hp
    exact ⟨U,hu,hp',by rwa [hu.interior_eq] at hU⟩

theorem Spatial.covariant (h : Spatial T M) (hM : Generated M) :
    T.Covariant (openNet (net T hM)).alg := by
  intro p S X
  change X ∈ field T M (interior (shifted p S)) ↔ T.act p X ∈ field T M (interior S)
  have hi : shifted p (interior S) = interior (shifted p S) :=
    (Homeomorph.addRight p).preimage_interior S
  rw [← hi,← h.field_shift p isOpen_interior,mem_conjugate]
  change _ ↔ (translation T p).conjStarAlgEquiv.symm
    ((translation T p).conjStarAlgEquiv X) ∈ _
  rw [StarAlgEquiv.symm_apply_apply]

open UniqueCFT.Modular.Inclusion

def openGround (G : Ground H) : Ground H where
  net := openNet G.net
  vacuum := G.vacuum
  cyclic U hu hn := by
    change UniqueCFT.Modular.Cyclic (G.net.alg (interior U)) G.vacuum
    rw [hu.interior_eq]
    exact G.cyclic U hu hn
  locality := by
    intro S U hs hu h
    change G.net.alg (interior U) ≤ (G.net.alg (interior S)).commutant
    rw [hs.interior_eq,hu.interior_eq]
    exact G.locality _ _ hs hu h

theorem open_compatible (T : Translation H) (hM : Generated M) :
    Notch.Compatible M (openNet (net T hM)) := by
  intro D U hd hu h
  change M D ≤ (net T hM).alg (interior U)
  rw [hu.interior_eq]
  exact compatible T hM hd hu h

end Surface

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
