module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Network
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading.Cluster

/-! The real magnetic pulses on a heated vacuum realize the intrinsic
joint spectrum. The spectral cap is needed only at a supporting law. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.WightmanAxiom
open Equator.Rigid (Region line spatial)
open Equator.Rigid.Special.Axis.Reading (realize)
open Equator.Rigid.Special.Axis.Margin (wedgeCoordinates)
open Equator.Projection (Pulses intrinsic)
open UniqueCFT.Cap UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Geometry.Sector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

structure Spacetime (G : Ground E) where
  kinematics : Kinematics G
  disk : Sector.DiskLaw G
  pulse : UniqueCFT.Entropy.Pulse.Propagates G.net
  rays : UniqueCFT.Entropy.Sector.Rays G
  motion : ℝ → Motion E
  vacuum : ∀ θ, motion θ G.vacuum = G.vacuum
  covariance : ∀ θ (V : Region), IsOpen V →
    conjugate (motion θ) (G.net.alg V) = G.net.alg (rotate θ '' V)

variable {S : LatticeFamily} {Q : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {η c C q : ℝ}
    {G : Ground E} {J : JointField 2 E (Fin 2)}

theorem pair_difference (hS : IsRawField S) (hQ : Q ∈ family S)
    (x y : Point 2) (hn : x ≠ y) :
    Equator.Magnetic.kernel Q 2 ![0,0] ![x,y] = spatial Q (y-x) := by
  rw [spatial,radial hS hQ hn,radial hS hQ (sub_ne_zero.mpr hn.symm),sub_zero,← neg_sub x y]
  simp only [radius,Pi.neg_apply,neg_sq]

theorem Spacetime.power (L : Spacetime G)
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hQ : Q ∈ family S) (hM : Reconstructs Q M W)
    (hw : J.Represents W) (hr : J.IsRegular) (ha : J.adjoint 0 = 0)
    (hΩ : G.vacuum = J.vacuum.val)
    (hl : ∀ U : Region, IsOpen U → Pulses J (G.net.alg U) (wedgeCoordinates ⁻¹' U))
    (hq : 0 < q) (hy : 0 < line Q 1)
    (hm : ∀ r > (0:ℝ), line Q r ≤ line Q 1 * r ^ (-q)) :
    ∀ r > (0:ℝ), line Q r = line Q 1 * r ^ (-q) := by
  obtain ⟨_,h⟩ := joint hS hQ
  obtain ⟨_,hJ⟩ := realize hM.2.2.1 (intrinsic hM).1 (pair_difference hS hQ)
    h hw hr ha (energy_marginal hS hg hη hc hC hQ h) hq
    (spectrum_capped hS hg hη hc hC hQ hy hm)
  exact network_power L.kinematics L.disk L.pulse L.rays L.vacuum L.covariance
    hS hg hη hc hC hQ h (hJ.local hΩ hl) hq hy hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
