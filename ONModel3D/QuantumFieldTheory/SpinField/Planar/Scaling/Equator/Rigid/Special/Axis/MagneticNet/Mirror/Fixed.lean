module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Boost.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Translate

/-! The modular mirror transports fixed wedge operators into the reflected wedge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Mirror

open QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Inclusion
open Projection.Gevrey (windows)

variable {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    {S : Projection.Entire.System A (windows (5/4))} {hl : A.IsLocal}
    {hw : A.Represents W} {hW : IsWightmanMultiplet W}
    {J : E →ₗᵢ[ℂ] H} {G : Ground H} {T : Translation H}

theorem fixed_forward (h : LocalEmbedding (ground S hl hw hW) G J)
    (K : Kinematics (ground S hl hw hW))
    (ht : T.Covariant G.net.alg) (hv : ∀ p, T.op p G.vacuum = G.vacuum)
    (hs : Null.Spectrum T)
    (hj : ∀ t x, J ((Transfer.translation S.regular S.adjoint hw hW).op (t,0,t) x) =
      T.op (t,0,t) (J x))
    {ι : Type*} (U : ι → Motion H)
    (hf : ∀ y, (∀ i, U i y = y) ↔ y ∈ Set.range J)
    (hm : ∀ i O, IsOpen O → conjugate (U i) (G.net.alg O) ≤ G.net.alg O)
    (p : Point) (L : Matrix (Fin 3) (Fin 3) ℝ) (hL : IsProperOrthochronous L)
    {Y : H →L[ℂ] H} (hy : Y ∈ G.net.alg (wedge p L hL))
    (hu : ∀ i, (U i).conjStarAlgEquiv Y = Y) :
    (mirror G.base).push Y ∈ G.net.alg (reflect ⁻¹' wedge p L hL) := by
  let C := mirror G.base
  obtain ⟨X, hx, ha, _⟩ := (fixed_frame p L hL h K U hf
    (fun i => hm i _ (wedge_open p L hL)) hy).mp hu
  apply C.mem_image.mp
  refine h.lift_mem_of_bounded (wedge_open p L hL) (wedge_standard p L hL G).2
    (C.image (G.net.alg (reflect ⁻¹' wedge p L hL))) ?_ hx hy ha
  intro V hV hb hsub A' hA B hB hab
  apply C.mem_image.mpr
  exact G.net.mono (Set.preimage_mono hsub)
    (h.mirror_bounded K (Transfer.translation_covariant S.regular S.adjoint hw hW S) ht hj
      (Null.translate ht hv hs).2 hV hb hA hB hab).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Mirror
end
