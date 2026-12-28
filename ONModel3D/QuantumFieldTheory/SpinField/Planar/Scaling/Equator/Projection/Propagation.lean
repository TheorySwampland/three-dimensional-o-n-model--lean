module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Propagation.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Propagation.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Propagation.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Propagation.Tube

/-!
# Time-direction special conformal identities from one diamond

The Ward residual inherits a distributional boundary from the same
ordered Wick kernel. Local vanishing determines its whole tube, so
no simultaneous dilation of all moment orders is required.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Propagation

open Critical QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open ConformalFieldTheory.Ward
open UniqueCFT.Tube (Boundary residual exists_variation)
open scoped Topology

variable {n : ℕ} {l : Fin n → Fin 2} {Δ : ℝ}
    {w : Test 2 n →L[ℂ] ℂ} {F : ComplexConfig 2 n → ℂ}
    {W : JointDistribution 2 (Fin 2)} {B : MomentFamily 2}

theorem operator_boundary (hf : DifferentiableOn ℂ F (forwardTube 2 n))
    (hb : HasBoundaryValue F w) (Δ : ℝ) :
    Boundary (residual Δ F) (operator Δ w) := by
  have h : Boundary F w.toLinearMap := ⟨hf, fun f _ => hb f⟩
  have hd := h.residual Δ
  refine ⟨hd.holo, fun f hc η hη => ?_⟩
  rw [operator_apply]
  exact hd.limit f hc η hη

theorem global_of_local (hf : DifferentiableOn ℂ F (forwardTube 2 n))
    (hb : HasBoundaryValue F w) (h : LocalRealTime Δ w) :
    RealTime Δ w := by
  obtain ⟨U, hu, hU⟩ := h
  obtain ⟨V, hv, hV⟩ := tensor_zero (operator Δ w) hu (by
    intro f hc hs
    choose g hg using fun i => exists_variation Δ (f i) (hc i)
    exact (operator_product w f g hg).trans (hU f hc hs g hg))
  have hd := operator_boundary hf hb Δ
  have hz := tube_zero hd hv fun f _ => hV f
  intro f hc g hg
  exact (operator_product w f g hg).symm.trans (boundary_zero hd hz (compact_tensor hc))

theorem realTime (hw : IsWightmanMultiplet W) (hb : IsJointWickPair B W)
    (h : UnitDiamond Δ (W n l)) : RealTime Δ (W n l) := by
  obtain ⟨F, hf, _, hF, _⟩ := hb n l
  exact global_of_local hf hF (local_of_translation hw h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Propagation
end
