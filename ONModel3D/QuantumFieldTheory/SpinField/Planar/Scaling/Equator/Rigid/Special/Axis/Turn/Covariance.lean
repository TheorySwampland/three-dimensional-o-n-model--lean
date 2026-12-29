module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum.Shift

/-! Transport standardness and the ordinary wedge boost in the same vacuum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn

open UniqueCFT.Cap UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Sector Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} (H : Vacuum.Shift G) {R : ℝ → Motion E}
    (hV : ∀ θ, R θ G.vacuum = G.vacuum)
    (hR : ∀ θ (V : Region), IsOpen V →
      conjugate (R θ) (G.net.alg V) = G.net.alg (rotate θ '' V))

include hV in
private theorem frame_vacuum (t θ : ℝ) : (R θ * H.op t) G.vacuum = G.vacuum := by
  change R θ (H.op t G.vacuum) = _
  rw [H.vacuum,hV]

include hR in
theorem frame_covariant (t θ : ℝ) {V : Region} (ho : IsOpen V) :
    conjugate (R θ * H.op t) (G.net.alg V) = G.net.alg (frame t θ '' V) := by
  rw [conjugate_mul,H.image t V ho,hR θ _ (isOpen_shifted ho _),frame_image]

include hR in
theorem wedge_covariant (t θ : ℝ) :
    conjugate (R θ * H.op t) (G.net.cut 0) = G.net.alg (wedge t 0 θ) := by
  have ho : IsOpen (wedge t 0 0) := by
    rw [wedge_zero]
    change IsOpen ({p : Point | -t < p.1} ∩ {p : Point | 0 < p.2.2})
    have hq : Continuous (fun p : Point => p.1) := continuous_fst
    have hv : Continuous (fun p : Point => p.2.2) := continuous_snd.comp continuous_snd
    exact (isOpen_lt (continuous_const (y := -t)) hq).inter
      (isOpen_lt (continuous_const (y := (0:ℝ))) hv)
  rw [conjugate_mul,H.base,hR θ _ ho,wedge_rotate]

include H hV hR in
theorem standard (t θ : ℝ) : StandardAt (G.net.alg (wedge t 0 θ)) G.vacuum :=
  G.base.transport (frame_vacuum H hV t θ) (wedge_covariant H hR t θ)

include hV hR in
theorem boost_eq (t θ s : ℝ) :
    boostAt G.vacuum (G.net.alg (wedge t 0 θ)) (Real.exp s) =
      (R θ * H.op t) * boostAt G.vacuum (G.net.cut 0) (Real.exp s) * (R θ * H.op t)⁻¹ := by
  have h := (canonical G.vacuum).covariant (G.net.cut 0) (R θ * H.op t)
    (frame_vacuum H hV t θ) _ (Real.exp_pos s)
  change boostAt G.vacuum (conjugate (R θ * H.op t) (G.net.cut 0)) (Real.exp s) = _ at h
  rwa [wedge_covariant H hR t θ] at h

include H hV hR in
/-- The translated and rotated modular boost acts geometrically on each open region. -/
theorem flow_covariant (K : Kinematics G) (t θ s : ℝ) {V : Region} (ho : IsOpen V) :
    conjugate (boostAt G.vacuum (G.net.alg (wedge t 0 θ)) (Real.exp s)) (G.net.alg V) =
      G.net.alg (flow t θ s '' V) := by
  let A := frame t θ
  let W := A.symm '' V
  have hw : IsOpen W := A.symm.isOpen_image.mpr ho
  have hback : A '' W = V :=
    (show Function.LeftInverse A A.symm from A.apply_symm_apply).image_image V
  have hforward : conjugate (R θ * H.op t) (G.net.alg W) = G.net.alg V :=
    (frame_covariant H hR t θ hw).trans (congrArg G.net.alg hback)
  have hinv : conjugate (R θ * H.op t)⁻¹ (G.net.alg V) = G.net.alg W := by
    rw [← hforward,conjugate_inv]
  rw [boost_eq H hV hR,conjugate_mul,conjugate_mul,hinv,
    K.boost_image _ (Real.exp_pos s) _ hw,
    frame_covariant H hR t θ (isOpen_boost_image (Real.exp_pos s) hw)]
  apply congrArg G.net.alg
  change A '' (boost (Real.exp s) '' (A.symm '' V)) =
    (fun x => A (boost (Real.exp s) (A.symm x))) '' V
  simp only [image_image]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn
