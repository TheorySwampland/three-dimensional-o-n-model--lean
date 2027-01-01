module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Row.Tilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Centering a self-adjoint contraction and dividing by two
preserves its control by the mixed matrix element norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Row

open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply expect_star)
open Cap.Local (response)
open Refined.Blend (Affine Prepared)
open ContinuousLinearMap
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {Y : H →L[ℂ] H} {b : ℝ} {F : H → ℝ}

def bias (Ω : H) (Y : H →L[ℂ] H) := (expect Ω Y).re

def centered (Ω : H) (Y : H →L[ℂ] H) : H →L[ℂ] H :=
  ((1/2:ℝ):ℂ) • (Y - (bias Ω Y : ℂ) • 1)

theorem Control.bias (h : Control M Ω Y b) [Nontrivial H] : |Row.bias Ω Y| ≤ b := by
  have he := h 1 (one_mem M) CStarRing.norm_one.le
  rw [mul_one] at he
  exact (Complex.abs_re_le_norm _).trans he

theorem centered_mem (hy : Y ∈ M.commutant) (Ω : H) : centered Ω Y ∈ M.commutant :=
  M.commutant.toStarSubalgebra.smul_mem
    (sub_mem hy (M.commutant.toStarSubalgebra.smul_mem (one_mem _) _)) _

theorem centered_self (hs : star Y = Y) (Ω : H) : star (centered Ω Y) = centered Ω Y := by
  simp only [centered,star_smul,star_sub,star_one,hs,Complex.star_def,Complex.conj_ofReal]

theorem centered_norm [Nontrivial H] (hΩ : ‖Ω‖ = 1) (hn : ‖Y‖ ≤ 1) : ‖centered Ω Y‖ ≤ 1 := by
  have hh : |bias Ω Y| ≤ 1 := (Complex.abs_re_le_norm _).trans (reading hΩ hn)
  rw [centered,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by norm_num)]
  have he := norm_sub_le Y ((bias Ω Y : ℂ) • (1 : H →L[ℂ] H))
  rw [norm_smul,Complex.norm_real,CStarRing.norm_one,mul_one,Real.norm_eq_abs] at he
  linarith only [hh,he,hn]

theorem centered_zero (hΩ : ‖Ω‖ = 1) (hs : star Y = Y) : expect Ω (centered Ω Y) = 0 := by
  have he := expect_star Ω Y
  rw [hs,Complex.star_def] at he
  rw [centered,map_smul,map_sub,map_smul,unit_expect hΩ,bias,Complex.conj_eq_iff_re.mp he.symm,
    smul_eq_mul,smul_eq_mul,mul_one,sub_self,mul_zero]

theorem Control.centered [Nontrivial H] (h : Control M Ω Y b) (hΩ : ‖Ω‖ = 1) :
    Control M Ω (Row.centered Ω Y) b := by
  intro A ha hn
  rw [Row.centered,smul_mul_assoc,sub_mul,smul_mul_assoc,one_mul,map_smul,map_sub,map_smul,
    norm_smul,Complex.norm_real,Real.norm_of_nonneg (by norm_num)]
  have he := norm_sub_le (expect Ω (Y*A)) ((Row.bias Ω Y:ℂ) • expect Ω A)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs] at he
  linarith only [he,h A ha hn,h.bias,mul_le_of_le_one_right (abs_nonneg (Row.bias Ω Y)) (reading hΩ hn)]

theorem response_centered (h : Affine M Ω F) (hy : Y ∈ M.commutant) :
    response F Ω (centered Ω Y Ω) = (response F Ω (Y Ω) - bias Ω Y * F Ω)/2 := by
  have hp : Blend.Prepared M Ω (Y Ω) := ⟨_,hy,rfl⟩
  have hh := (origin M Ω).smul (-(bias Ω Y:ℂ))
  rw [neg_smul,Complex.coe_smul] at hh
  rw [centered,_root_.smul_apply,sub_apply,_root_.smul_apply,one_apply_eq_self,
    Complex.coe_smul,Complex.coe_smul,sub_eq_add_neg,scale h (hp.add hh),add h hp hh,
    neg,scale h (origin M Ω),vacuum h]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Row
