module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading.Cluster

/-! On the chosen physical vacuum, localization of the reconstructed
magnetic pulses forces a supporting bound to be an equality. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading

open MeasureTheory Critical Critical.Interaction Collision NonGaussian Margin
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open UniqueCFT.Cap UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Projection (Pulses)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {q : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {R : ℝ → Motion E} {J : JointField 2 E (Fin 2)}

theorem power (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hM : Reconstructs Q M W)
    (hw : J.Represents W) (hr : J.IsRegular) (ha : J.adjoint 0 = 0)
    (hq : 0 < q) (hy : 0 < line Q 1)
    (hm : ∀ r > (0:ℝ), line Q r ≤ line Q 1 * r ^ (-q))
    (K : Kinematics G) (hD : Sector.DiskLaw G)
    (hP : UniqueCFT.Entropy.Pulse.Propagates G.net)
    (hY : UniqueCFT.Entropy.Sector.Rays G)
    (hV : ∀ θ, R θ G.vacuum = G.vacuum)
    (hR : ∀ θ (V : Region), IsOpen V →
      conjugate (R θ) (G.net.alg V) = G.net.alg (rotate θ '' V))
    (hΩ : G.vacuum = J.vacuum.val)
    (hl : ∀ U : Region, IsOpen U → Pulses J (G.net.alg U) (wedgeCoordinates ⁻¹' U)) :
    ∀ r > (0:ℝ), line Q r = line Q 1 * r ^ (-q) := by
  obtain ⟨_,h,_,_,hJ⟩ := cluster hν hS hp hQ hM hw hr ha hq hy hm
  exact Crossing.InNet.power K hD hP hY hV hR hν hS hp hQ h (hJ.local hΩ hl) hq hy hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading
