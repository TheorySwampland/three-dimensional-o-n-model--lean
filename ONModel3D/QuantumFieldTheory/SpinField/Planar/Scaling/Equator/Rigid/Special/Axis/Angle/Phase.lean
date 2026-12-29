module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle.Future
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.AffineGram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.RealStandard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Apply the angular phase to a supporting magnetic cluster law.
The auxiliary Wightman vacuum enters only to identify its ordered pair. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle

open MeasureTheory Critical Critical.Interaction Collision NonGaussian Margin Vacuum UniqueCFT.Cap
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Sector
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Projection.Inversion (TwoPoint)
open Transfer (past)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {q : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E} {σ : Measure EnergyPoint}
    {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hq : 0 < q) (h₂ : q < 2)

include hν hS hp hQ hq h₂

theorem pair {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {A : JointField 2 Y (Fin 2)} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    (hline : ∀ r > (0:ℝ), line Q r = line Q 1 * r ^ (-q))
    (hM : Reconstructs Q M W) (hw : A.Represents W) (hr : A.IsRegular) (ha : A.adjoint 0 = 0) :
    TwoPoint A (q/2) (line Q 1) := by
  apply Rigid.twoPoint hw hr ha hM.2.2.1 (Projection.intrinsic hM).1 _
    (by linarith only [hq]) (by linarith only [h₂])
  intro x y hxy
  rw [Rigid.radial hν hS hp hQ hxy, hline _ (radius_pos (sub_ne_zero.mpr hxy)),
    powerKernel, show -2 * (q/2) = -q by ring]

theorem phase (hy : 0 < line Q 1) (h : Law (spatial Q) σ)
    (hline : ∀ r > (0:ℝ), line Q r = line Q 1 * r ^ (-q))
    (K : Kinematics G) (hD : Sector.DiskLaw G)
    (hP : UniqueCFT.Entropy.Pulse.Propagates G.net)
    (hY : UniqueCFT.Entropy.Sector.Rays G)
    (hV : ∀ θ, R θ G.vacuum = G.vacuum)
    (hR : ∀ θ (V : Region), IsOpen V →
      conjugate (R θ) (G.net.alg V) = G.net.alg (rotate θ '' V))
    (hJ : Crossing.InNet G J)
    (ht : T.Covariant G.net.alg) (hΩ : ∀ s, T.op (ofSpaceTime s 0 0) G.vacuum = G.vacuum)
    (hmove : ∀ s x, J (timePhase s x) = T.op (ofSpaceTime s 0 0) (J x))
    {F : RealTest} (hf : Projection.Inside Projection.Inversion.future F) :
    Projection.phaseFactor (q/2) • J (spectralLeg σ F) ∈
      (network G (wedgeCoordinates '' past 1)).symplComp := by
  obtain ⟨_,_,hM,_,_⟩ := Magnetic.reconstructs hν hS hp hQ
  obtain ⟨Y,hE,hI,hC,A,hr,ha,_,hw⟩ := hM.2.2.2.1.vacuum
  let := hE
  let := hI
  let := hC
  have hd := fun r hr => le_of_eq (hline r hr)
  obtain ⟨hdense,hclose⟩ := realWindows_cluster hν hS hp hQ h hq hy hd
  have he (r : ℝ) (hr : 0 < r) : line Q r = line Q 1 * r ^ (-(2*(q/2))) := by
    rw [show 2*(q/2) = q by ring,hline r hr]
  exact future K hD hP hY hV hR hJ ht hΩ hmove h (spatial_radial hν hS hp hQ)
    (energy_marginal hν hS hp hQ h) hq (capped hν hS hp hQ hy hd)
    (pair hν hS hp hQ hq h₂ hline hM hw hr (ha 0)) (by linarith only [hq])
    (fun _ _ => spectralLeg_ordered_of_power hν hS hp hQ hM h
      (by linarith only [hq]) (by linarith only [h₂]) hy he)
    hdense hclose hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle
