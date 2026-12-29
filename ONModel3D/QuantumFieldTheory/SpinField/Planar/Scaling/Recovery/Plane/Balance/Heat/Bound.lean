module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Optimize.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Optimize.Price
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Optimize.Interval
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Tactic.Ring

/-! The spectral window bounds both the tensor weight and the scalar
normalization, uniformly in the matrix dimensions. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat

open Matrix Optimize
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

theorem kron_norm {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix I I ℝ) (B : Matrix J J ℝ) : ‖A ⊗ₖ B‖ ≤ ‖A‖*‖B‖ := by
  by_cases hA : A = 0
  · simp [hA]
  by_cases hB : B = 0
  · simp [hB]
  let U := ‖A‖⁻¹ • A
  let V := ‖B‖⁻¹ • B
  have ha := norm_ne_zero_iff.mpr hA
  have hb := norm_ne_zero_iff.mpr hB
  have hU : ‖U‖ ≤ 1 := by
    simp only [U,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg A)),
      inv_mul_cancel₀ ha,le_refl]
  have hV : ‖V‖ ≤ 1 := by
    simp only [V,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg B)),
      inv_mul_cancel₀ hb,le_refl]
  have heu : A = ‖A‖ • U := by simp only [U,smul_smul,mul_inv_cancel₀ ha,one_smul]
  have hev : B = ‖B‖ • V := by simp only [V,smul_smul,mul_inv_cancel₀ hb,one_smul]
  have hn : 0 ≤ ‖A‖*‖B‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    ‖A ⊗ₖ B‖ = ‖(‖A‖ • U) ⊗ₖ (‖B‖ • V)‖ := by rw [← heu,← hev]
    _ = (‖A‖*‖B‖)*‖U ⊗ₖ V‖ := by
      rw [smul_kronecker,kronecker_smul,smul_smul,norm_smul,Real.norm_of_nonneg hn]
    _ ≤ ‖A‖*‖B‖ := mul_le_of_le_one_right hn (kron_contraction hU hV)

theorem sqrt_norm {L : ℝ} {h : Matrix I I ℝ} (hh : h ∈ box I L) :
    ‖CFC.sqrt h‖ ≤ Real.exp (L/2) := by
  have hp : 0 ≤ h := (positive hh).posSemidef.nonneg
  obtain ⟨e,d,he,hd,hbounds⟩ := Optimize.diagonal_data hh
  have hn : ‖h‖ ≤ Real.exp L := by
    rw [← he h,hd,l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos L).le).mpr fun i => ?_
    rw [Real.norm_of_nonneg ((Real.exp_pos (-L)).le.trans (hbounds i).1)]
    exact (hbounds i).2
  rw [CFC.norm_sqrt h hp,Real.exp_half]
  exact Real.sqrt_le_sqrt hn

omit [Fintype I] in
private theorem twice_lower {r : ℝ} {h : Matrix I I ℝ} (hr : 0 ≤ r)
    (hh : r • (1 : Matrix I I ℝ) ≤ h) :
    r^2 • (1 : Matrix (D I) (D I) ℝ) ≤ twice h := by
  have hp : 0 ≤ r • (1 : Matrix I I ℝ) := (PosSemidef.one.smul hr).nonneg
  simpa only [twice,smul_kronecker,kronecker_smul,smul_smul,one_kronecker_one,← pow_two]
    using kron_mono hp hh hp hh

private theorem trace_pair_nonneg {P Q : Matrix I I ℝ}
    (hp : P.PosSemidef) (hq : Q.PosSemidef) : 0 ≤ (P*Q).trace := by
  let S := CFC.sqrt P
  have hs : Sᴴ = S := (CFC.sqrt_nonneg P).posSemidef.isHermitian.eq
  have hsq : S*S = P := CFC.sqrt_mul_sqrt_self P hp.nonneg
  have h := (hq.conjTranspose_mul_mul_same S).trace_nonneg
  rw [hs,trace_mul_cycle,hsq] at h
  exact h

set_option synthInstance.maxSize 512 in
theorem price_lower {L : ℝ} {h : Matrix I I ℝ} (hh : h ∈ box I L)
    {P : Matrix (G I) (G I) ℝ} (hp : P.PosSemidef) (ht : P.trace = 1) :
    Real.exp (-(16*L)) ≤ price P h := by
  let a := Real.exp (-L)
  have h₁ := twice_lower (Real.exp_pos (-L)).le hh.1
  have h₂ := twice_lower (sq_nonneg a) h₁
  have h₃ := twice_lower (sq_nonneg (a^2)) h₂
  have h₄ := twice_lower (sq_nonneg ((a^2)^2)) h₃
  have he : (((a^2)^2)^2)^2 = Real.exp (-(16*L)) := by
    rw [← pow_mul,← pow_mul,← pow_mul]
    change Real.exp (-L) ^ (16:ℕ) = _
    rw [← Real.exp_natCast_mul]
    simp only [Nat.cast_ofNat,mul_neg]
  have hlo : Real.exp (-(16*L)) • (1 : Matrix (G I) (G I) ℝ) ≤ copies h := by
    rw [← he]
    exact h₄
  have hs := trace_pair_nonneg hp (Matrix.le_iff.mp hlo)
  rw [mul_sub,trace_sub,Matrix.mul_smul,Matrix.mul_one,trace_smul,smul_eq_mul,ht,mul_one] at hs
  exact sub_nonneg.mp hs

set_option synthInstance.maxSize 512 in
theorem inv_sqrt_price {L : ℝ} {h : Matrix I I ℝ} (hh : h ∈ box I L)
    {P : Matrix (G I) (G I) ℝ} (hp : P.PosSemidef) (ht : P.trace = 1) :
    1 / Real.sqrt (price P h) ≤ Real.exp (8*L) := by
  calc
    _ ≤ 1 / √(Real.exp (-(16*L))) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.2 (Real.exp_pos _))
        (Real.sqrt_le_sqrt (price_lower hh hp ht))
    _ = Real.exp (8*L) := by
      rw [← Real.exp_half,one_div,← Real.exp_neg]
      congr 1
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat
end
