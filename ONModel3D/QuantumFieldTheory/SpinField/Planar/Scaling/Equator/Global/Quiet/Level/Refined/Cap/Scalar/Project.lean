module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Propagation
import UniqueCFT.Analysis.Modular.Complement
import UniqueCFT.Analysis.Modular.Invariant

/-! The normalized preparation is tested by its even vacuum-free
part. The averaging projector commutes with taking the modular
quarter power, including on the opposite side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar

open UniqueCFT.Modular Quarter
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply)
open scoped Real InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : Motion H} {M : VonNeumannAlgebra H} {Ω : H} {Y : H →L[ℂ] H}
    {K : Submodule ℂ H} [K.HasOrthogonalProjection]

def center (Ω : H) (U : Motion H) : H →L[ℂ] H :=
  (2:ℂ)⁻¹ • (ContinuousLinearMap.id ℂ H + U.toContinuousLinearEquiv.toContinuousLinearMap) -
    (innerSL ℂ Ω).smulRight Ω

omit [CompleteSpace H] in
theorem center_apply (Ω : H) (U : Motion H) (z : H) :
    center Ω U z = (2:ℂ)⁻¹ • (z + U z) - ⟪Ω,z⟫_ℂ • Ω := rfl

theorem test_one (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) :
    test h h' 1 (π/2) = Ω := by
  have he := Gap.reaches h h' (one_mem M)
  rw [star_one,one_apply_eq_self] at he
  refine unique (V := fun t => (unitary (standard h h') t).toLinearIsometry)
    (fun _ => motion_zero ..) (half_pos Real.pi_pos) he ?_
  exact ⟨fun _ => Ω,differentiableOn_const _,continuousOn_const,⟨_,fun _ _ _ => le_rfl⟩,
    fun t => (unitary_vacuum h h' t).symm,fun t => (unitary_vacuum h h' t).symm⟩

theorem centered (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (hm : conjugate U M = M) (hu : U Ω = Ω) (hy : Y ∈ M.commutant) (hx : ‖Y Ω‖ = 1) :
    center Ω U (Gap.start h h' Y) = Gap.average h h' U Y := by
  have ht := Gap.pairing h h' hy 1 (one_mem M)
  rw [expect_apply,one_apply_eq_self,inner_self_eq_norm_sq_to_K,hx,test_one] at ht
  rw [center_apply,← ht,start_move h h' hm hu hy]
  simp [Gap.average]

theorem start_mem (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (hk : ∀ t : ℝ, ∀ x ∈ K, unitary (standard h h') t x ∈ K)
    (hy : Y ∈ M.commutant) (hx : star Y (Y Ω) ∈ K) : Gap.start h h' Y ∈ K := by
  have hd : Cyclic M.commutant.commutant Ω := by rwa [VonNeumannAlgebra.commutant_commutant]
  refine retain (U := fun t => (unitary (standard h' hd) t).toLinearIsometry)
    (fun _ => motion_zero ..) (Gap.reaches h' hd (mul_mem (star_mem hy) hy))
    (half_pos Real.pi_pos) ?_
  intro t
  change motion (standard h' hd) t (star (star Y * Y) Ω) ∈ K
  rw [standard_commutant h h' hd,motion_complement,star_mul,star_star,
    mul_apply_eq_comp]
  exact hk _ _ hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar
