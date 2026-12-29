module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Kinematics
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Lift.Frame
import UniqueCFT.Entropy.WordTransport

/-! Compression and fixed observables for every Poincaré translate
of a wedge, including wedges with tilted edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open Projection.Entire (System)
open Projection.Gevrey (windows)
open Transfer (frame frame_motion frame_motion_image frame_spacelike)

variable {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (p : Point) (L : Matrix (Fin 3) (Fin 3) ℝ) (hL : IsProperOrthochronous L)

def wedge : Set Point := frame p L hL '' region 0

theorem wedge_open : IsOpen (wedge p L hL) :=
  (frame p L hL).isOpenMap _ (isOpen_region 0)

theorem frame_apart (G : Ground H) :
    G.net.alg (frame p L hL '' opposite 0) ≤ (G.net.alg (wedge p L hL)).commutant := by
  apply G.locality _ _ (wedge_open _ _ _) ((frame p L hL).isOpenMap _ (isOpen_opposite 0))
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact (frame_spacelike p L hL x y).mpr (spacelike_opposite hx hy)

theorem wedge_standard (G : Ground H) :
    StandardAt (G.net.alg (wedge p L hL)) G.vacuum := by
  refine ⟨G.cyclic _ (wedge_open _ _ _) (Allowed.zero.nonempty.image _), ?_⟩
  have hn : (opposite 0).Nonempty := by
    obtain ⟨x,hx⟩ := Allowed.zero.nonempty
    exact ⟨reflect x,by simpa only [opposite,neg_zero,Set.mem_preimage,reflect,
      neg_neg] using hx⟩
  exact UniqueCFT.Entropy.PulseWord.Algebra.Cyclic.mono
    (G.cyclic _ ((frame p L hL).isOpenMap _ (isOpen_opposite 0)) (hn.image _))
    (frame_apart p L hL G)

variable {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    {S : Projection.Entire.System A (windows (5/4))} {hl : A.IsLocal}
    {hw : A.Represents W} {hW : IsWightmanMultiplet W}
    {J : E →ₗᵢ[ℂ] H} {G : Ground H}
    (h : LocalEmbedding (ground S hl hw hW) G J)
    (K : Kinematics (ground S hl hw hW))

include K in
theorem frame_duality :
    ((net S).alg (wedge p L hL)).commutant =
      (net S).alg (frame p L hL '' opposite 0) := by
  rw [wedge, ← frame_motion_image S hw hW p L hL _ (isOpen_region 0),
    ← frame_motion_image S hw hW p L hL _ (isOpen_opposite 0), conjugate_commutant]
  exact congrArg (conjugate (frame_motion S hw hW p L hL)) (wedge_duality K)

include K h

theorem compress_frame {B : H →L[ℂ] H} (hb : B ∈ G.net.alg (wedge p L hL)) :
    compress J B ∈ (net S).alg (wedge p L hL) :=
  h.compress_local ((frame p L hL).isOpenMap _ (isOpen_opposite 0))
    (frame_apart p L hL G) (frame_duality p L hL K) hb

theorem fixed_frame {ι : Type*} (U : ι → Motion H)
    (hf : ∀ y, (∀ i, U i y = y) ↔ y ∈ Set.range J)
    (hm : ∀ i, conjugate (U i) (G.net.alg (wedge p L hL)) ≤ G.net.alg (wedge p L hL))
    {Y : H →L[ℂ] H} (hY : Y ∈ G.net.alg (wedge p L hL)) :
    (∀ i, (U i).conjStarAlgEquiv Y = Y) ↔
      ∃ X ∈ (net S).alg (wedge p L hL),
        (∀ x, Y (J x) = J (X x)) ∧ (∀ x, star Y (J x) = J (star X x)) :=
  fixed_iff_lift (wedge_standard p L hL G).2 h.vacuum
    (fun _ => compress_frame p L hL h K) U hf hm hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
