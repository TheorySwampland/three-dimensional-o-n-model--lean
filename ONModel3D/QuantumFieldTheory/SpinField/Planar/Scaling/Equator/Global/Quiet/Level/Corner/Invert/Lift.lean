module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Boost.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
import UniqueCFT.Analysis.Modular.Exchange
import UniqueCFT.Entropy.WordTransport

/-! A property of a von Neumann algebra that holds for the lifts of all pulses
in a region holds for the lifts of all magnetic operators of the region. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom
open Projection (Inside)
open Projection.Entire (System Letter)
open Projection.Gevrey (windows)
open Rigid.Special.Axis.Margin (wedgeCoordinates)
open Rigid.Special.Axis.MagneticNet
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge
open UniqueCFT.Entropy.PulseWord.Algebra (meet anti)

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    {S : System A (windows (5/4))} {hl : A.IsLocal} {hw : A.Represents W} {hW : IsWightmanMultiplet W}
    {G : Ground H} {J : E →ₗᵢ[ℂ] H} {O : Set Point} {X : E →L[ℂ] E} {Y : H →L[ℂ] H}

theorem lift_mem_of_pulse (h : LocalEmbedding (ground S hl hw hW) G J)
    (ho : IsOpen O) (hs : Cyclic (G.net.alg O).commutant G.vacuum) (R : VonNeumannAlgebra H)
    (hb : ∀ p : Letter (windows (5/4)), Inside (wedgeCoordinates ⁻¹' O) p.2.val → ∀ t : ℝ,
      ∀ B ∈ G.net.alg O, (∀ x, B (J x) = J (S.pulse p t x)) →
        (∀ x, star B (J x) = J (star (S.pulse p t) x)) → B ∈ R)
    (hx : X ∈ (net S).alg O) (hy : Y ∈ G.net.alg O) (ha : ∀ x, Y (J x) = J (X x)) : Y ∈ R := by
  let M := meet (G.net.alg O) R
  have hMO : M ≤ G.net.alg O := fun _ hB => hB.1
  have hc := UniqueCFT.Entropy.PulseWord.Algebra.Cyclic.mono hs (anti hMO)
  have hcomm (B : H →L[ℂ] H) (hB : B ∈ M.commutant) : Commute X (compress J B) := by
    let C : VonNeumannAlgebra E :=
      { toStarSubalgebra := StarSubalgebra.centralizer ℂ {compress J B}
        centralizer_centralizer' := by simp }
    have hle : (net S).alg O ≤ C := by
      refine (algebra_le S).mpr fun p hp t => ?_
      obtain ⟨Z,hZ,_,hz,hstar⟩ := h.strong ho hs (X := S.pulse p t) (S.pulse_mem hp t)
      have hZM : Z ∈ M := ⟨hZ,hb p hp t Z hZ hz hstar⟩
      change S.pulse p t ∈ StarSubalgebra.centralizer ℂ {compress J B}
      rw [StarSubalgebra.mem_centralizer_iff]
      rintro F rfl
      refine ⟨(compress_commutes hz hstar (VonNeumannAlgebra.mem_commutant_iff.mp hB Z hZM)).symm.eq, ?_⟩
      rw [← compress_star]
      exact (compress_commutes hz hstar
        (VonNeumannAlgebra.mem_commutant_iff.mp (star_mem hB) Z hZM)).symm.eq
    exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp (show X ∈ StarSubalgebra.centralizer ℂ _ from hle hx)
      (compress J B) rfl).1.symm
  have hc' : Cyclic M.commutant (J (ground S hl hw hW).vacuum) := by rwa [h.vacuum]
  obtain ⟨Z,hZ,_,hz,_⟩ := strong_lift hc' hcomm
  have he : Y = Z := eq_of_vacuum hs hy (hMO hZ) (by rw [← h.vacuum, ha, hz])
  rw [he]
  exact hZ.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner
