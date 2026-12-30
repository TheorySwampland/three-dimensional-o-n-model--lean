module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Rotation.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Rotation.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Rotation.Line

/-! A single product of three physical motions acts on all open
regions avoiding the finite pole, including regions meeting the
image of infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Rotation

open Set
open Corner (circle flip rotateSphere Rotations)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ComplexConjugate
open UniqueCFT.Geometry.Wedge (conjugate_mul)
open scoped Topology

theorem circle_open {A : Set ℂ} (hA : IsOpen A) {w : ℂ} (hw : w ∉ A) {s : ℝ} (hs : 0 < s) :
    IsOpen (circle w s '' A) := by
  have h : circle w s '' A = circle w s ⁻¹' A := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      rwa [mem_preimage,circle_twice w hs]
    · exact fun hz => ⟨_,hz,circle_twice w hs z⟩
  rw [h]
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have hn : z ≠ w := by
    rintro rfl
    rw [mem_preimage,circle,sub_self,Corner.flip_zero,smul_zero,add_zero] at hz
    exact hw hz
  have hf : ContinuousAt (fun z => Corner.flip (z-w)) z :=
    (Corner.continuousAt_flip (sub_ne_zero.mpr hn)).comp (f := fun t => t-w)
      (continuousAt_id.sub continuousAt_const)
  have hc : ContinuousAt (circle w s) z := continuousAt_const.add (hf.const_smul (s^2 : ℝ))
  exact hc.preimage_mem_nhds (hA.mem_nhds hz)

theorem of_factors {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} (ha : Axial G ξ) (hl : Line G ξ) (hg : Great G ξ) :
    Rotations G ξ := by
  intro a b h
  by_cases hb : b = 0
  · subst b
    have h₀ : a ≠ 0 := by rintro rfl; norm_num at h
    obtain ⟨u,hΩ,hξ,hU⟩ := ha (a / conj a) (by
      rw [norm_div,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr h₀)])
    exact ⟨u,hΩ,hξ,fun A hA _ _ _ => by rw [hU _ hA,funext (plane_case a)]⟩
  have hs : 0 < 2/‖b‖ := div_pos two_pos (norm_pos_iff.mpr hb)
  obtain ⟨u,hu,hu',hU⟩ := hg (centre a b) hs (great_radius h hb)
  obtain ⟨v,hv,hv',hV⟩ := hl
  obtain ⟨q,hq,hq',hQ⟩ := ha (-b / conj b) (by
    rw [norm_div,norm_neg,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr hb)])
  refine ⟨q * (v * u),?_,fun T => ?_,fun A hA _ _ hden => ?_⟩
  · change q (v (u G.vacuum)) = _
    rw [hu,hv,hq]
  · change q (v (u (ξ T))) = _
    rw [hu',hv',hq']
  · have hw : centre a b ∉ A := fun hz =>
      off_pole hb (hden _ (subset_closure hz)) rfl
    have ho := circle_open hA hw hs
    have ho' : IsOpen (conj '' (circle (centre a b) (2/‖b‖) '' A)) :=
      Complex.conjLIE.toHomeomorph.isOpenMap _ ho
    rw [conjugate_mul,conjugate_mul,hU _ hA hw,hV _ ho,hQ _ ho',image_image,image_image]
    exact congrArg _ (Set.image_congr fun z hz => (oblique h hb (hden z (subset_closure hz))).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Rotation
