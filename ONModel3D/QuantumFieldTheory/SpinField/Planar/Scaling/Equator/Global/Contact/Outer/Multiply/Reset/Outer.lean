module

public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Abel

/-! Rank-one matrices of real amplitudes, viewed as complex operators.
A change of a unit-bounded amplitude costs at most twice its Euclidean distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset

open Matrix InnerProductSpace
open scoped Matrix.Norms.L2Operator

variable {B : Type*}

def realOuter (f : B → ℝ) : Matrix B B ℂ :=
  Matrix.of fun x y => (f x : ℂ) * (f y : ℂ)

theorem realOuter_star (f : B → ℝ) : star (realOuter f) = realOuter f := by
  ext x y
  simp only [Matrix.star_apply,realOuter,Matrix.of_apply,star_mul,Complex.star_def,Complex.conj_ofReal]

def amplitudeVector (f : B → ℝ) : EuclideanSpace ℂ B :=
  WithLp.toLp 2 fun x => (f x : ℂ)

theorem amplitudeVector_sub (f g : B → ℝ) :
    amplitudeVector f - amplitudeVector g = amplitudeVector (fun x => f x - g x) := by
  ext x
  exact (Complex.ofReal_sub _ _).symm

variable [Fintype B]

theorem amplitudeVector_norm_sq (f : B → ℝ) : ‖amplitudeVector f‖ ^ 2 = ∑ x, (f x)^2 := by
  simp only [EuclideanSpace.norm_sq_eq,amplitudeVector,Complex.norm_real,Real.norm_eq_abs,sq_abs]

variable [DecidableEq B]

theorem toEuclideanCLM_realOuter (f : B → ℝ) :
    toEuclideanCLM (𝕜 := ℂ) (n := B) (realOuter f) =
      rankOne ℂ (amplitudeVector f) (amplitudeVector f) := by
  apply ContinuousLinearMap.coe_injective
  rw [coe_toEuclideanCLM_eq_toEuclideanLin]
  apply (toEuclideanLin (𝕜 := ℂ) (m := B) (n := B)).symm.injective
  rw [LinearEquiv.symm_apply_apply,symm_toEuclideanLin_rankOne]
  ext x y
  simp only [realOuter,Matrix.of_apply,vecMulVec_apply,amplitudeVector,WithLp.ofLp_toLp,
    Pi.star_apply,Complex.star_def,Complex.conj_ofReal]

theorem norm_realOuter_le_one {f : B → ℝ} (hf : ‖amplitudeVector f‖ ≤ 1) :
    ‖realOuter f‖ ≤ 1 := by
  rw [← l2_opNorm_toEuclideanCLM,toEuclideanCLM_realOuter,norm_rankOne,← sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) hf 2).trans_eq (one_pow 2)

theorem norm_realOuter_sub_le {f g : B → ℝ} (hf : ‖amplitudeVector f‖ ≤ 1)
    (hg : ‖amplitudeVector g‖ ≤ 1) :
    ‖realOuter f - realOuter g‖ ≤ 2 * ‖amplitudeVector f - amplitudeVector g‖ := by
  rw [← l2_opNorm_toEuclideanCLM,map_sub,toEuclideanCLM_realOuter,toEuclideanCLM_realOuter]
  let x := amplitudeVector f
  let y := amplitudeVector g
  have h : rankOne ℂ x x - rankOne ℂ y y =
      rankOne ℂ (x-y) x + rankOne ℂ y (x-y) := by
    rw [map_sub,_root_.sub_apply,map_sub,sub_add_sub_cancel]
  change ‖rankOne ℂ x x - rankOne ℂ y y‖ ≤ 2 * ‖x-y‖
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_rankOne,norm_rankOne,two_mul]
  exact add_le_add
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hf (norm_nonneg (x-y)))
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hg (norm_nonneg (x-y)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset
end
