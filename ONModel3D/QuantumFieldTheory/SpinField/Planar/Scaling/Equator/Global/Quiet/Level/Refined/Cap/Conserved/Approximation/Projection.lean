module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Row.Price
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The real projection of a commutant test controls every mixed expectation needed for the price estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Approximation

open Real UniqueCFT.Modular
open Refined.Blend (Affine Polynomial loss loss_pos)
open Cap.Local (response)
open Cap.Row (self line)
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply)
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x : H} {Y : H →L[ℂ] H} {P s : ℝ} {F : H → ℝ} {m : ℕ}

local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal


abbrev space (M : VonNeumannAlgebra H) (Ω : H) : Submodule ℝ H :=
  (localSpace M Ω).toSubmodule

instance complete (M : VonNeumannAlgebra H) (Ω : H) : CompleteSpace (space M Ω) :=
  (localSpace M Ω).isClosed.completeSpace_coe

def project (M : VonNeumannAlgebra H) (Ω : H) : self M.commutant →ₗ[ℝ] H where
  toFun Y := (space M Ω).starProjection (Y.val Ω)
  map_add' A B := map_add _ (A.val Ω) (B.val Ω)
  map_smul' c A := map_smul _ c (A.val Ω)

theorem control (hΩ : ‖Ω‖ = 1) (W : self M.commutant) :
    Row.Control M Ω W.val ‖project M Ω W‖ := by
  refine Row.self_control W.property.1 W.property.2 fun B hB hs hn => ?_
  have hb : B Ω ∈ space M Ω := selfAdjoint_mem hB hs Ω
  have hβ : ‖B Ω‖ ≤ 1 := (B.le_of_opNorm_le hn Ω).trans_eq (by rw [hΩ,one_mul])
  have he : expect Ω (W.val*B) = ⟪W.val Ω,B Ω⟫_ℂ := by
    rw [expect_apply,mul_apply_eq_comp,← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint,W.property.2]
  have ht := Submodule.starProjection_inner_eq_zero (W.val Ω) _ hb
  rw [inner_sub_left] at ht
  rw [he]
  change ⟪W.val Ω,B Ω⟫_ℝ ≤ _
  rw [sub_eq_zero.mp ht]
  exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hβ)

theorem estimate (hF : Affine M Ω F) (hΩ : ‖Ω‖ = 1)
    (hP : Polynomial M Ω F P m) (h₁ : 0 ≤ P) (hs : 1 ≤ s) (Y : self M.commutant) :
    |line hF Y| ≤ 162*P*loss s m*(‖project M Ω Y‖ + exp (-s)*‖Y‖) := by
  have hl := loss_pos hs m
  by_cases hz : Y = 0
  · rw [hz,map_zero,abs_zero]
    positivity
  have hy := norm_pos_iff.mpr hz
  let W := ‖Y‖⁻¹ • Y
  have hw : ‖W‖ ≤ 1 := by
    unfold W
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hy.le),
      inv_mul_cancel₀ hy.ne']
  have he := Row.price hF hΩ W.property.1 W.property.2 hw (control hΩ W)
    (norm_nonneg _) hP h₁ hs
  change |line hF W| ≤ _ at he
  unfold W at he
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hy),inv_mul_le_iff₀ hy,
    map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hy.le)] at he
  refine he.trans_eq ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Approximation
end
