module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Place
import Mathlib.Tactic.Ring

/-! The double cone over a disk of any radius carries the magnetic field in
the unit of its radius. The earlier fields are the later ones seen by the
modular conjugation of a wedge, which acts on both spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom Filter Set
open Critical.Reconstruction (timeMirror timeMirror_apply)
open Projection (Inside Pulses leg exterior phaseFactor)
open Projection.Entire (System)
open Projection.Gevrey (windows)
open Projection.Inversion (region future plane)
open Rigid.Special.Axis
open Rigid.Special.Axis.MagneticNet (LocalEmbedding ground net)
open Rigid.Special.Axis.Margin
open Rigid.Special.Axis.Vacuum (network)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion ClosedSubmodule
open UniqueCFT.Geometry.Wedge
open scoped InnerProductSpace ComplexConjugate Topology

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


variable {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    (S : System A (windows (5/4))) (hl : A.IsLocal) (hw : A.Represents W) (hW : IsWightmanMultiplet W)
    {G : Ground H} {J : E →ₗᵢ[ℂ] H} (h : LocalEmbedding (ground S hl hw hW) G J)


variable {Δ : ℝ} {T : Translation H}
    (hp : ∀ a f, Inside future f → phaseFactor Δ • J (leg A a f) ∈
      (network G (wedgeCoordinates '' Transfer.past 1)).symplComp)
    (hc : T.Covariant G.net.alg) (hv : ∀ s, T.op (ofSpaceTime s 0 0) G.vacuum = G.vacuum)
    (hT : ∀ s x, J ((Transfer.translation S.regular S.adjoint hw hW).op (ofSpaceTime s 0 0) x) =
      T.op (ofSpaceTime s 0 0) (J x))
    (KN : Kinematics (ground S hl hw hW)) (KG : Kinematics G) {C : Conjugation E}
    (hC : ∀ w, C.act (A.vector w) = A.vector (Transfer.mapTests Margin.Wedge.test w))

include h hp hc hv hT KN KG hC in
/-- Fields earlier than a double cone, with the opposite phase, lie in its complement. -/
theorem earlier_mem (s : ℝ) (a : Fin 2) {f g : RealTest} (hf : Inside (later s) f)
    (hg : ∀ x, g x = f (timeMirror x)) :
    conj (phaseFactor Δ) • J (leg A a g) ∈ (real G s).symplComp := by
  let f' : RealTest := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ Margin.Wedge.spatial f
  have hf' : Inside (later s) f' := by
    let e := Margin.Wedge.spatial.toHomeomorph
    refine ⟨hf.1.comp_homeomorph e,fun x hx => ?_⟩
    change x ∈ tsupport (⇑f ∘ e) at hx
    rw [tsupport_comp_eq_preimage] at hx
    have hh : s + ‖plane (Margin.Wedge.spatial x)‖ < Margin.Wedge.spatial x 0 := hf.2 hx
    have hn : ‖plane (Margin.Wedge.spatial x)‖ = ‖plane x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [plane_square,plane_square,Margin.Wedge.spatial_apply,Margin.Wedge.spatial_apply]
      simp
    rw [hn,Margin.Wedge.spatial_apply] at hh
    change s + ‖plane x‖ < x 0
    simpa using hh
  have hm := later_mem S hw hW hp hc hv hT s a hf'
  have himg : (mirror G.base).image (double G s) ≤ double G s := by
    refine (KG.mirror_image _ (image_open (cone_open s))).trans_le (G.net.mono ?_)
    rintro p hp'
    obtain ⟨x,hx,he⟩ := hp'
    refine ⟨Margin.Wedge.frame x,?_,?_⟩
    · have hh : |x 0| + ‖plane x‖ < s := hx
      change |Margin.Wedge.frame x 0| + ‖plane (Margin.Wedge.frame x)‖ < s
      have hn : ‖plane (Margin.Wedge.frame x)‖ = ‖plane x‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [plane_square,plane_square,Margin.Wedge.frame_apply]
        simp
      rw [hn,Margin.Wedge.frame_apply]
      simpa using hh
    · have hr : p = reflect (wedgeCoordinates x) := by
        rw [he]
        simp [reflect]
      rw [hr,Margin.Wedge.frame_apply]
      simp only [wedgeCoordinates_apply,ofSpaceTime,reflect]
      refine Prod.ext ?_ (Prod.ext rfl ?_)
      · change -x 1 - -x 0 = -(x 1 - x 0)
        ring
      · change -x 1 + -x 0 = -(x 1 + x 0)
        ring
  have hz := Projection.mirror himg (modularConjugation_vacuum G.base.1 G.base.2) hm
  rw [map_smulₛₗ,(h.boost_mirror KN).2,(MagneticNet.wedge_identity S hl hw hW C hC).2] at hz
  have he : C.act (leg A a f') = leg A a g := by
    refine (hC [(a,JointField.complexify f')]).trans (congrArg (fun k => A.vector [(a,k)]) ?_)
    ext x
    rw [Margin.Wedge.test_apply]
    change conj ((f (Margin.Wedge.spatial (Margin.Wedge.frame x)) : ℝ) : ℂ) = ((g x : ℝ) : ℂ)
    rw [Complex.conj_ofReal,hg]
    refine congrArg (fun y => ((f y : ℝ) : ℂ)) ?_
    ext i
    rw [Margin.Wedge.spatial_apply,Margin.Wedge.frame_apply,timeMirror_apply]
    fin_cases i <;> simp [QFTInfra.OsterwalderSchraderAxiom.timeReflection]
  rwa [he] at hz

include h hp hc hv hT KN KG hC in
/-- The double cone over a disk of radius s carries the field in units of s. -/
theorem placed {s : ℝ} (hs : 0 < s) : Placed (rescaled Δ (inv_pos.mpr hs) A) J (double G s) Δ := by
  have hΩ : J (rescaled Δ (inv_pos.mpr hs) A).vacuum.val = G.vacuum := h.vacuum
  have hin {D D' : Set (Point 2)} (hD : ∀ x, s⁻¹ • x ∈ D → x ∈ D') {f : RealTest}
      (hf : Inside D f) : Inside D' (stretch Δ (inv_pos.mpr hs) f) :=
    stretch_inside Δ (inv_pos.mpr hs) hD hf
  refine ⟨?_,fun a f hf => ?_,fun a f hf => ?_,fun a f hf => ?_,fun a f g hf hg => ?_⟩ <;> rw [hΩ]
  · exact double_standard G hs
  · rw [rescaled_leg]
    refine embed_leg S hl hw hW h (image_open (cone_open s)) a ?_
    rw [image_preimage]
    exact hin (fun x hx => (cone_scale hs).mp hx) hf
  · rw [rescaled_leg]
    have hi := hin (D' := {x | s + |x 0| ≤ ‖plane x‖}) (fun x hx => ?_) hf
    · exact outside_mem S hl hw hW h hs a hi.1 hi.2
    have hh := far_of_exterior hx
    rw [plane_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
      show (s⁻¹ • x) 0 = s⁻¹ * x 0 from rfl,abs_mul,abs_of_pos (inv_pos.mpr hs),
      ← mul_le_mul_iff_right₀ hs,mul_add,mul_one,mul_inv_cancel_left₀ hs.ne',
      mul_inv_cancel_left₀ hs.ne'] at hh
    exact hh
  · rw [rescaled_leg]
    exact later_mem S hw hW hp hc hv hT s a (hin (fun x hx => (later_scale hs).mp hx) hf)
  · rw [rescaled_leg]
    refine earlier_mem S hl hw hW h hp hc hv hT KN KG hC s a
      (hin (fun x hx => (later_scale hs).mp hx) hf) fun x => ?_
    rw [stretch_apply,stretch_apply,hg,map_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk
