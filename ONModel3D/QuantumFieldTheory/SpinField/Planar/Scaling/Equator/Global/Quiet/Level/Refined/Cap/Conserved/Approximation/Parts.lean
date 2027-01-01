module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Row.Price
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Align.Distance
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! The two self-adjoint parts of a preparation lie in the same commutant and each has norm bounded by the original preparation. -/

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



open Complex (I)

private theorem part_bound (Y : H →L[ℂ] H) : ‖Read.Align.part Y‖ ≤ ‖Y‖ := by
  rw [Read.Align.part,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by norm_num)]
  have hh := norm_add_le Y (star Y)
  rw [norm_star] at hh
  linarith only [hh]

theorem parts (hy : Y ∈ M.commutant) :
    ∃ A B : self M.commutant, ‖A.val‖ ≤ ‖Y‖ ∧ ‖B.val‖ ≤ ‖Y‖ ∧
      Y = A.val + I • B.val := by
  have hp {W : H →L[ℂ] H} (hw : W ∈ M.commutant) :
      Read.Align.part W ∈ M.commutant :=
    M.commutant.toStarSubalgebra.smul_mem (add_mem hw (star_mem hw)) _
  have hi : -I • Y ∈ M.commutant := M.commutant.toStarSubalgebra.smul_mem hy _
  refine ⟨⟨_,hp hy,(Read.Align.part_self _).star_eq⟩,
    ⟨_,hp hi,(Read.Align.part_self _).star_eq⟩,part_bound _,(part_bound _).trans_eq ?_,?_⟩
  · rw [norm_smul,norm_neg,Complex.norm_I,one_mul]
  change Y = Read.Align.part Y + I • Read.Align.part (-I • Y)
  rw [Read.Align.part,Read.Align.part,star_smul,Complex.star_def,map_neg,Complex.conj_I,
    neg_neg,smul_comm I,smul_add I,smul_smul I,smul_smul I,mul_neg,Complex.I_mul_I,neg_neg,
    one_smul,neg_one_smul,← smul_add]
  rw [show Y + star Y + (Y + -star Y) = (2:ℂ) • Y by module,smul_smul]
  norm_num

theorem split_response (hF : Affine M Ω F) (A B : self M.commutant) :
    response F Ω (A.val Ω + I • B.val Ω) = response F Ω (A.val Ω) := by
  have ha : Blend.Prepared M Ω (A.val Ω) := ⟨_,A.property.1,rfl⟩
  have hb : Blend.Prepared M Ω (B.val Ω) := ⟨_,B.property.1,rfl⟩
  rw [Row.add hF ha (hb.smul _),Local.response_imaginary hF B.property.1 B.property.2,add_zero]

theorem reverse_response (hF : Affine M Ω F) (A B : self M.commutant) :
    response F Ω (-I • (A.val Ω + I • B.val Ω)) = response F Ω (B.val Ω) := by
  rw [smul_add,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul,neg_smul,add_comm]
  have ha : Blend.Prepared M Ω (A.val Ω) := ⟨_,A.property.1,rfl⟩
  have hb : Blend.Prepared M Ω (B.val Ω) := ⟨_,B.property.1,rfl⟩
  rw [Row.add hF hb (show Blend.Prepared M Ω (-(I • A.val Ω)) by
    rw [← neg_smul]; exact ha.smul _),Row.neg,Local.response_imaginary hF A.property.1 A.property.2,
    neg_zero,add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Approximation
end
