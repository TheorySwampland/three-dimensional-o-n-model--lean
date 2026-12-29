module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Power.Step
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order

/-! # Thermal operator bounds tested on arbitrary endpoint columns -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab

open Matrix WithLp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem trace_columns (U : Matrix I I ℂ) :
    (Uᴴ * U).trace.re = ∑ j, ‖(toLp 2 (U.col j) : EuclideanSpace ℂ I)‖^2 := by
  rw [Matrix.trace,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diag_apply,Matrix.mul_apply,Complex.re_sum,EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((starRingEnd ℂ) (U i j) * U i j).re = ‖U i j‖^2
  rw [← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem trace_columns_le (X V : Matrix I I ℂ) :
    ((X*V)ᴴ * (X*V)).trace.re ≤ ‖X‖^2 * (Vᴴ*V).trace.re := by
  rw [trace_columns,trace_columns,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let x : EuclideanSpace ℂ I := toLp 2 (V.col j)
  rw [col_mul_eq_mulVec_col,← toEuclideanCLM_toLp,← mul_pow,← l2_opNorm_toEuclideanCLM]
  exact pow_le_pow_left₀ (norm_nonneg _) ((toEuclideanCLM (n := I) (𝕜 := ℂ) X).le_opNorm x) _

theorem trace_paired (U B V : Matrix I I ℂ) :
    ‖(Uᴴ*B*V).trace‖^2 ≤ ‖B‖^2 * ((Uᴴ*U).trace.re * (Vᴴ*V).trace.re) := by
  rw [Matrix.mul_assoc]
  refine (Chess.trace_cauchy Uᴴ (B*V)).trans ?_
  rw [conjTranspose_conjTranspose,trace_mul_comm U Uᴴ,mul_left_comm (‖B‖^2)]
  exact mul_le_mul_of_nonneg_left (trace_columns_le B V) (Chess.trace_gram_nonneg _)

omit [DecidableEq I] in
private theorem trace_close (X B Y G : Matrix I I ℂ) :
    ((X*Gᴴ)ᴴ * B * (Y*Gᴴ)).trace = (Xᴴ * B * Y * (Gᴴ*G)).trace := by
  rw [conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm G]
  simp only [Matrix.mul_assoc]

/-- A thermal trace is bounded using only the operator norm of the
insertion and the two quadratic readings at its endpoints. -/
theorem thermal_cauchy (U B V : Matrix I I ℂ) {A : Matrix I I ℂ}
    (hA : A.PosSemidef) :
    ‖(Uᴴ * B * V * A).trace‖^2 ≤
      ‖B‖^2 * ((Uᴴ * U * A).trace.re * (Vᴴ * V * A).trace.re) := by
  obtain ⟨G,hG⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  change A = Gᴴ * G at hG
  have hu := trace_close U 1 U G
  have hv := trace_close V 1 V G
  simp only [mul_one] at hu hv
  rw [hG,← trace_close,← hu,← hv]
  exact trace_paired (U*Gᴴ) B (V*Gᴴ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab
end
