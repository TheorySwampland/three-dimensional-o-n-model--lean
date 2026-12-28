module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Propagation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Calibration

/-!
# The first magnetic projection and every real-time component word

The two-point input can be measured in the Euclidean field law before
choosing a regular realization of its joint reconstruction. Higher
orders enter the comparison through Hermitian polynomial trials.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.WightmanAxiom
open UniqueCFT.Modular Inversion Rigid
open ConformalFieldTheory.Ward (RealTime)
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : JointField 2 E (Fin 2)} {M : VonNeumannAlgebra E} {W : JointDistribution 2 (Fin 2)}
    {μ : FieldLaw 2} {B : MomentFamily 2} {Δ c : ℝ} {n : ℕ} {P : Set E}
    (hM : Cyclic M J.vacuum.val) (hM' : Cyclic M.commutant J.vacuum.val)
    (hp : Pulses J M region) (he : Exchange J M region) (hw : J.Represents W)

include hM hM' hp he hw

theorem realTime (ht : TwoPoint J Δ c) (hΔ : 0 ≤ Δ)
    (hW : IsWightmanMultiplet W) (hb : IsJointWickPair B W)
    (hP : (localSpace M J.vacuum.val : Set E) ⊆ closure P)
    (h : NoGain J region region P) (l : Fin n → Fin 2) : RealTime Δ (W n l) :=
  Propagation.realTime hW hb (unitDiamond hM hM' hp he hw ht hΔ hP h l)

theorem realTime_of_calibrated (hr : J.IsRegular) (had : J.adjoint 0 = 0)
    (hm : Reconstructs μ B W) (hu : Calibrated μ Δ) (ha : 0 < line μ 1)
    (hΔ : 0 ≤ Δ) (hd : Δ < 1) {G : Set (E →L[ℂ] E)}
    (hg : (M : Set (E →L[ℂ] E)) ⊆ G.centralizer.centralizer)
    (hx : ∀ a ∈ Submonoid.closure (G ∪ star G), Expands J region a)
    (h : NoGain J region region (Submodule.span ℝ (trials J region) : Set E))
    (l : Fin n → Fin 2) : RealTime Δ (W n l) :=
  realTime hM hM' hp he hw (hu.twoPoint ha hm hw hr had hΔ hd) hΔ
    hm.2.2.2.1 hm.2.2.1 (dense_of_expansion hg hx) h l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
