module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Test
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Function

/-! Squared Euclidean and Hilbert–Schmidt norms for real matrices.
Every norm bound below is on a squared norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank

open Matrix Finset
open PhaseDiagram.Decay.Deficit.Schatten (eigenvector eigenvector_dot mulVec_eigenvector
  func func_congr func_mul func_mulVec func_transpose func_posSemidef func_add func_id
  func_one dot_func bessel_eigenvector posSemidef_transpose sum_eigenvector)

variable {T : Type} [Fintype T] {A B : Matrix T T ℝ} {L F : ℝ}

def energy (v : T → ℝ) : ℝ := ∑ i, v i ^ 2

def mass (A : Matrix T T ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

def Op (A : Matrix T T ℝ) (L : ℝ) : Prop :=
  ∀ v : T → ℝ, energy (A *ᵥ v) ≤ L * energy v

theorem energy_nonneg (v : T → ℝ) : 0 ≤ energy v := sum_nonneg fun _ _ => sq_nonneg _

theorem energy_eq (v : T → ℝ) : energy v = v ⬝ᵥ v := by simp only [energy, sq, dotProduct]

theorem energy_add (u v : T → ℝ) : energy (u + v) ≤ 2 * energy u + 2 * energy v := by
  simp only [energy, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_le_sum fun i _ => by nlinarith only [sq_nonneg (u i - v i)]

theorem energy_smul (v : T → ℝ) (a : ℝ) : energy (a • v) = a^2 * energy v := by
  simp only [energy, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem dot_sq_le (u v : T → ℝ) : (u ⬝ᵥ v)^2 ≤ energy u * energy v :=
  Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem dot_transpose (u v : T → ℝ) (A : Matrix T T ℝ) :
    u ⬝ᵥ Aᵀ *ᵥ v = (A *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, vecMul_transpose]

theorem energy_mulVec (A : Matrix T T ℝ) (v : T → ℝ) :
    energy (A *ᵥ v) = v ⬝ᵥ (Aᵀ * A) *ᵥ v := by
  rw [← mulVec_mulVec, dot_transpose, energy_eq]

theorem Op.transpose (h : Op A L) (hL : 0 ≤ L) : Op Aᵀ L := by
  intro v
  refine Spectral.norm_dual (Q := fun i x => A x i) hL (fun w => ?_) v
  simpa only [energy, Matrix.mulVec, dotProduct, mul_comm (w _)] using h w

theorem Op.mul (h : Op A L) (g : Op B F) (hL : 0 ≤ L) : Op (A * B) (L * F) := by
  intro v
  rw [← mulVec_mulVec, mul_assoc]
  exact (h _).trans (mul_le_mul_of_nonneg_left (g v) hL)

theorem mass_nonneg (A : Matrix T T ℝ) : 0 ≤ mass A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem mass_transpose (A : Matrix T T ℝ) : mass Aᵀ = mass A := Finset.sum_comm

theorem mass_eq (A : Matrix T T ℝ) : mass A = (Aᵀ * A).trace := by
  simp only [mass, trace, diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact sum_comm

theorem mass_col (A : Matrix T T ℝ) : mass A = ∑ i, energy (A.col i) := sum_comm

theorem energy_col (A : Matrix T T ℝ) (i : T) : energy (A.col i) = (Aᵀ * A) i i := by
  simp only [energy, Matrix.mul_apply, Matrix.col_apply, Matrix.transpose_apply, sq]

theorem col_mul (A B : Matrix T T ℝ) (i : T) : (A * B).col i = A *ᵥ B.col i := rfl

theorem Op.mass_left (h : Op A L) (B : Matrix T T ℝ) : mass (A * B) ≤ L * mass B := by
  rw [mass_col, mass_col, Finset.mul_sum]
  exact sum_le_sum fun i _ => h (B.col i)

theorem Op.mass_right (h : Op A L) (B : Matrix T T ℝ) : mass (B * Aᵀ) ≤ L * mass B := by
  rw [← mass_transpose, transpose_mul, transpose_transpose]
  exact (h.mass_left _).trans_eq (by rw [mass_transpose])

variable [DecidableEq T]

theorem energy_eigenvector (h : A.IsHermitian) (i : T) : energy (eigenvector h i) = 1 := by
  rw [energy_eq, eigenvector_dot, ite_eq_left rfl]

theorem mass_basis (h : A.IsHermitian) (B : Matrix T T ℝ) :
    mass B = ∑ i, energy (B *ᵥ eigenvector h i) := by
  rw [mass_eq, trace_mul_comm]
  have he : B * Bᵀ = B * (∑ i, vecMulVec (eigenvector h i) (eigenvector h i)) * Bᵀ := by
    rw [sum_eigenvector h, Matrix.mul_one]
  rw [he, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_vecMulVec, vecMulVec_mul, trace_vecMulVec, vecMul_transpose, energy_eq]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank
end
