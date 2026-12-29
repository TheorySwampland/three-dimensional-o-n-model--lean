module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Boost.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Translate

/-! The fixed part of each tilted physical wedge is transported by the
actual modular boosts. Only the magnetic wedge has to be dual. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Diamond (boostMatrix boostMatrix_proper)
open Projection.Gevrey (windows)
open Transfer (frame frame_trans frame_apply lorentzFrame_boost_log)

theorem boosted_wedge {r : ℝ} (hr : 0 < r) (p : Point)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (hL : IsProperOrthochronous L) :
    ∃ (q : Point) (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsProperOrthochronous A),
      boost r '' wedge p L hL = wedge q A hA := by
  let B := boostMatrix 0 (Real.log r)
  have hB : IsProperOrthochronous B := boostMatrix_proper 0 _
  have he (x : Point) : frame 0 B hB x = boost r x := by
    rw [frame_apply,add_zero]
    exact (lorentzFrame_boost_log hr _).trans
      (congrArg (boost r) (Margin.wedgeCoordinates.apply_symm_apply x))
  refine ⟨Margin.wedgeCoordinates (Transfer.lorentzFrame B hB (Margin.wedgeCoordinates.symm p)) + 0,
    B*L,Transfer.proper_mul hB hL,?_⟩
  unfold wedge
  rw [Set.image_image,← funext he]
  change ((frame p L hL).trans (frame 0 B hB)) '' region 0 = _
  rw [frame_trans]

variable {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    {S : Projection.Entire.System A (windows (5/4))} {hl : A.IsLocal}
    {hw : A.Represents W} {hW : IsWightmanMultiplet W}
    {J : E →ₗᵢ[ℂ] H} {G : Ground H} {T : Translation H}
    (h : LocalEmbedding (ground S hl hw hW) G J)
    (K : Kinematics (ground S hl hw hW))
    (ht : T.Covariant G.net.alg) (hv : ∀ p, T.op p G.vacuum = G.vacuum)
    (hs : Null.Spectrum T)
    (hj : ∀ t x, J ((Transfer.translation S.regular S.adjoint hw hW).op (t,0,t) x) =
      T.op (t,0,t) (J x))
    {ι : Type*} (U : ι → Motion H)
    (hf : ∀ y, (∀ i, U i y = y) ↔ y ∈ Set.range J)
    (hm : ∀ i O, IsOpen O → conjugate (U i) (G.net.alg O) ≤ G.net.alg O)

include h K ht hv hs hj hf hm

private theorem fixed_forward {r : ℝ} (hr : 0 < r) (p : Point)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (hL : IsProperOrthochronous L)
    {Y : H →L[ℂ] H} (hy : Y ∈ G.net.alg (wedge p L hL))
    (hu : ∀ i, (U i).conjStarAlgEquiv Y = Y) :
    let B := boostAt G.vacuum (G.net.cut 0) r
    B.conjStarAlgEquiv Y ∈ G.net.alg (boost r '' wedge p L hL) ∧
      ∀ i, (U i).conjStarAlgEquiv (B.conjStarAlgEquiv Y) = B.conjStarAlgEquiv Y := by
  let B := boostAt G.vacuum (G.net.cut 0) r
  let N := ground S hl hw hW
  let D := boostAt N.vacuum (N.net.cut 0) r
  have hB (x) : J (D x) = B (J x) := (h.boost_mirror K).1 r x
  obtain ⟨X,hx,ha,_⟩ := (fixed_frame p L hL h K U hf
    (fun i => hm i _ (wedge_open p L hL)) hy).mp hu
  have hmoved : B.conjStarAlgEquiv Y ∈ G.net.alg (boost r '' wedge p L hL) :=
    h.extend_boost K hr (Transfer.translation_covariant S.regular S.adjoint hw hW S) ht hj
      ((Null.translate ht hv hs).1 r hr) (wedge_open _ _ _) (wedge_standard p L hL G).2 hx hy ha
  refine ⟨hmoved,?_⟩
  intro i
  obtain ⟨q,R,hR,he⟩ := boosted_wedge hr p L hL
  rw [he] at hmoved
  apply lift_fixed (wedge_standard q R hR G).2 h.vacuum
    (fun x => (hf (J x)).mpr ⟨x,rfl⟩ i) (hm i _ (wedge_open _ _ _)) hmoved
    (X := D.conjStarAlgEquiv X)
  intro x
  obtain ⟨z,rfl⟩ := D.surjective x
  rw [hB, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,B.symm_apply_apply,D.symm_apply_apply,ha,hB]

theorem fixed_transport {r : ℝ} (hr : 0 < r) (p : Point)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (hL : IsProperOrthochronous L)
    (Y : H →L[ℂ] H) :
    let B := boostAt G.vacuum (G.net.cut 0) r
    (Y ∈ G.net.alg (wedge p L hL) ∧ ∀ i, (U i).conjStarAlgEquiv Y = Y) ↔
      (B.conjStarAlgEquiv Y ∈ G.net.alg (boost r '' wedge p L hL) ∧
      ∀ i, (U i).conjStarAlgEquiv (B.conjStarAlgEquiv Y) = B.conjStarAlgEquiv Y) := by
  let B := boostAt G.vacuum (G.net.cut 0) r
  constructor
  · rintro ⟨hy,hu⟩
    exact fixed_forward h K ht hv hs hj U hf hm hr p L hL hy hu
  rintro ⟨hy,hu⟩
  obtain ⟨q,R,hR,he⟩ := boosted_wedge hr p L hL
  rw [he] at hy
  have hback := fixed_forward h K ht hv hs hj U hf hm (inv_pos.mpr hr) q R hR hy hu
  have hb : boostAt G.vacuum (G.net.cut 0) r⁻¹ = B.symm := by
    dsimp only [B]
    rw [boostAt_eq G.base,boostAt_eq G.base,Real.log_inv,unitary_neg]
    rfl
  have hw' : boost r⁻¹ '' wedge q R hR = wedge p L hL := by
    rw [← he,Set.image_image]
    simp only [boost_inv hr,Set.image_id']
  change (B.conjStarAlgEquiv Y ∈ _) at hy
  dsimp only at hback
  rw [hw',hb,← LinearIsometryEquiv.symm_conjStarAlgEquiv,StarAlgEquiv.symm_apply_apply] at hback
  exact hback

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
