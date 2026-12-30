module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Comparison.Patch

/-! The ambient spacetime suffices for the magnetic power and exchange
tests. The phase relation comes back through the same isometry. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface

open Critical Critical.Interaction QFTInfra.WightmanAxiom
open Equator.Rigid (line Region)
open Equator.Rigid.Special.Axis.MagneticNet (LocalEmbedding)
open Equator.Rigid.Special.Axis.Margin (wedgeCoordinates spectralLeg_leg windowOf
  windowOf_smooth windowOf_compact)
open Equator.Rigid.Special.Axis.Reading (realize read_mem)
open Equator.Projection (Pulses intrinsic)
open Equator.Projection.Inversion (region)
open UniqueCFT.Modular.Inclusion (Ground)

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Ground E} {G : Ground H} {J : E →ₗᵢ[ℂ] H} (L : Spacetime G)
    (h : LocalEmbedding N G J) {S : LatticeFamily} {Q : FieldLaw 2}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {A : JointField 2 E (Fin 2)} {η c C q : ℝ}

include L h

theorem power
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hQ : Q ∈ family S) (hM : Reconstructs Q M W)
    (hw : A.Represents W) (hr : A.IsRegular) (ha : A.adjoint 0 = 0)
    (hΩ : N.vacuum = A.vacuum.val)
    (hl : ∀ U : Region, IsOpen U → Pulses A (N.net.alg U) (wedgeCoordinates ⁻¹' U))
    (hq : 0 < q) (hy : 0 < line Q 1)
    (hm : ∀ r > (0:ℝ), line Q r ≤ line Q 1 * r ^ (-q)) :
    ∀ r > (0:ℝ), line Q r = line Q 1 * r ^ (-q) := by
  obtain ⟨_,hs⟩ := joint hS hQ
  obtain ⟨_,hV⟩ := realize hM.2.2.1 (intrinsic hM).1 (pair_difference hS hQ)
    hs hw hr ha (energy_marginal hS hg hη hc hC hQ hs) hq
    (spectrum_capped hS hg hη hc hC hQ hy hm)
  exact network_power L.kinematics L.disk L.pulse L.rays L.vacuum L.covariance
    hS hg hη hc hC hQ hs (inNet h (hV.local hΩ hl)) hq hy hm

theorem comparison
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hQ : Q ∈ family S) (hM : Reconstructs Q M W)
    (hw : A.Represents W) (hr : A.IsRegular) (ha : A.adjoint 0 = 0)
    (hΩ : N.vacuum = A.vacuum.val)
    (hl : ∀ U : Region, IsOpen U → Pulses A (N.net.alg U) (wedgeCoordinates ⁻¹' U))
    (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hline : ∀ r > (0:ℝ), line Q r = line Q 1 * r ^ (-q)) :
    Equator.Projection.Comparison W (q/2) (line Q 1) region region := by
  obtain ⟨σ,hs⟩ := joint hS hQ
  have hk := (intrinsic hM).1
  obtain ⟨V,hV⟩ := realize hM.2.2.1 hk (pair_difference hS hQ) hs hw hr ha
    (energy_marginal hS hg hη hc hC hQ hs) hq
    (spectrum_capped hS hg hη hc hC hQ hy (fun r hr => le_of_eq (hline r hr)))
  have hm (g : RealTest) (hgc : HasCompactSupport ⇑g) :=
    read_mem hM.2.2.1 hk (pair_difference hS hQ) hs (windowOf_smooth g) (windowOf_compact hgc)
  refine comparison_of_exchange hS hg hη hc hC hQ hM hs hq h₂ hy hline
    (Equator.Rigid.Special.Axis.Transfer.exchange_of_pulses hΩ hl hr ha hw ?_)
  intro f hf
  apply network_pull h (wedgeCoordinates.toHomeomorph.isOpenMap _
    (Equator.Rigid.Special.Axis.Transfer.past_open 1))
  rw [← spectralLeg_leg hV hm _ hf.1,map_smul]
  exact L.phase hS hg hη hc hC hQ hM hs hq h₂ hy hline (inNet h (hV.local hΩ hl)) hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface
