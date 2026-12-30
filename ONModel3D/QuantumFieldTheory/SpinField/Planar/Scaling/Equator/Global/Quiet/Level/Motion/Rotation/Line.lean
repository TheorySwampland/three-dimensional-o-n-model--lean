module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Source.Great
public import UniqueCFT.Geometry.Pulse.Frame

/-! Reflection in the real axis from the mirror of the wedge. A great
circle transports the wedge to the hemisphere disk, allowing the
source invariance to be checked on its centred mirror. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Rotation

open Set
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ComplexConjugate
open UniqueCFT.Geometry.Wedge (Point reflect)
open UniqueCFT.Geometry.Pulse (plane shadow develop mem_shadow reflect_spacelike isOpen_develop)
open UniqueCFT.Entropy.Pulse (planeNet_open)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open Thermal.Dose.Transport.Physical (mirror_transport)

theorem reflect_shadow (p : Point) (z : ℂ) :
    conj z ∈ shadow (reflect p) ↔ z ∈ shadow p := by
  have h : plane (conj z) = reflect (plane z) := rfl
  rw [mem_shadow,mem_shadow,h,reflect_spacelike]

theorem reflect_develop (A : Set ℂ) :
    reflect ⁻¹' develop A = develop (conj '' A) := by
  ext p
  change shadow (reflect p) ⊆ A ↔ shadow p ⊆ conj '' A
  constructor
  · exact fun hp z hz => ⟨conj z,hp ((reflect_shadow p z).mpr hz),starRingEnd_self_apply z⟩
  · intro hp z hz
    have hz' := (reflect_shadow p (conj z)).mp (by rwa [starRingEnd_self_apply])
    obtain ⟨y,hy,he⟩ := hp hz'
    exact (starRingEnd ℂ).injective he ▸ hy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H}

def Line (G : Ground H) (ξ : ℝ → H) : Prop :=
  ∃ u : Motion H, u G.vacuum = G.vacuum ∧ (∀ T, u (ξ T) = ξ T) ∧
    ∀ A : Set ℂ, IsOpen A → conjugate u (planeNet G.net A) = planeNet G.net (conj '' A)

theorem line_of_disk (K : Kinematics G) (C : Conjugation H) (hΩ : C.act G.vacuum = G.vacuum)
    (hn : ∀ A, IsOpen A → C.image (planeNet G.net A) = planeNet G.net A)
    (he : planeNet G.net (Metric.ball 0 2) = double G 2)
    (hg : Great G ξ) (hξ : ∀ T, C.act (ξ T) = ξ T)
    (hd : ∀ T, (mirror (double_standard G two_pos)).act (ξ T) = ξ T) :
    Line G ξ := by
  obtain ⟨u,hu,hv,hh⟩ := hg.hemisphere
  have hm := mirror_transport G.base (double_standard G two_pos) hu (hh.trans he)
  refine ⟨C.act.trans (mirror G.base).act,?_,fun T => ?_,fun A ho => ?_⟩
  · change (mirror G.base).act (C.act G.vacuum) = _
    rw [hΩ]
    exact modularConjugation_vacuum _ _
  · change (mirror G.base).act (C.act (ξ T)) = _
    apply u.injective
    rw [hξ,← hm,hv,hd]
  · have hc : IsOpen (conj '' A) := Complex.conjLIE.toHomeomorph.isOpenMap A ho
    rw [conjugate_product,hn _ ho,planeNet_open _ ho,planeNet_open _ hc,
      K.mirror_image _ (isOpen_develop ho),reflect_develop]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Rotation
