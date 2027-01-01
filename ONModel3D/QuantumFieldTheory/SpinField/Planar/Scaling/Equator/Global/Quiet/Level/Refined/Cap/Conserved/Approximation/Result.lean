module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Approximation.Parts
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Approximation.Self
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single standard vector controls both components of the response for all bounded commutant preparations, with the original exponential accuracy. -/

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



theorem approximate (u : Cyclic M Ω) (v : Cyclic M.commutant Ω)
    (hF : Affine M Ω F) (hΩ : ‖Ω‖ = 1) (hP : Polynomial M Ω F P m)
    (h₁ : 0 ≤ P) (hs : 1 ≤ s) :
    let D := 162*P*loss s m
    ∃ x ∈ (standard u v).toClosedSubmodule, ‖x‖ ≤ D ∧
      ∀ Y ∈ M.commutant, ‖⟪x,Y Ω⟫_ℂ - (response F Ω (Y Ω) : ℂ) -
        Complex.I * (response F Ω (-Complex.I • Y Ω) : ℂ)‖ ≤ 2 * D * exp (-s) * ‖Y‖ := by
  obtain ⟨x,hx,hn,he⟩ := self_adjoint u v hF hΩ hP h₁ hs
  refine ⟨x,hx,hn,fun Y hy => ?_⟩
  obtain ⟨A,B,ha,hb,hy⟩ := parts hy
  have hl := loss_pos hs m
  let D := 162*P*loss s m
  have hd : 0 ≤ D*exp (-s) := by unfold D; positivity
  let r (T : self M.commutant) :=
    ⟪x,T.val Ω⟫_ℂ - (response F Ω (T.val Ω) : ℂ)
  have ht (T : self M.commutant) (hT : ‖T.val‖ ≤ ‖Y‖) :
      ‖r T‖ ≤ D*exp (-s)*‖Y‖ :=
    (he _ T.property.1 T.property.2).trans (mul_le_mul_of_nonneg_left hT hd)
  have hm : ‖r A + Complex.I * r B‖ ≤ 2 * D * exp (-s) * ‖Y‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,one_mul]
    linarith only [ht A ha,ht B hb]
  change _ ≤ 2 * D * exp (-s) * ‖Y‖
  refine le_trans (le_of_eq (congrArg norm ?_)) hm
  rw [hy,add_apply,smul_apply,
    split_response hF,reverse_response hF,inner_add_right,inner_smul_right]
  unfold r
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Approximation
end
