module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Transform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Test
public import UniqueCFT.Entropy.SSA.Spectrum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Optimize.Spectrum
import Mathlib.Tactic.Ring

/-! Two reflected real boards joined by one heat kernel. A column
of the orthogonal heat resolution gives one board mode. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board

open Matrix Finset
open UniqueCFT.Entropy.SSA (Resolution)
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator

variable {I J : Type} [Fintype J] [DecidableEq J] {T : Matrix J J ℝ}
    {A : J → Matrix I I ℝ} {ρ z B : ℝ} {g : ℕ}

def sew (A : J → Matrix I I ℝ) (W : Matrix J J ℝ) : Matrix (I × I) (I × I) ℝ :=
  ∑ i, ∑ j, W i j • (A i ⊗ₖ A j)

def mode (A : J → Matrix I I ℝ) (d : Resolution T) (k : J) : Matrix I I ℝ :=
  ∑ i, d.U i k • A i

def reading (A : J → Matrix I I ℝ) (d : Resolution T) (ρ z : ℝ) (g : ℕ) (k : J) :=
  Real.sqrt (ρ^g/z) • mode A d k

theorem entry_power (d : Resolution T) (g : ℕ) (i j : J) :
    (T^g) i j = ∑ k, d.U i k * d.val k ^ g * d.U j k := by
  have h (n : ℕ) : T ^ n = Optimize.spectral d (fun k => d.val k ^ n) := by
    induction n with
    | zero => simp only [pow_zero,Optimize.spectral,diagonal_one,Matrix.mul_one,d.right]
    | succ n ih =>
      rw [pow_succ,ih]
      exact (congrArg (_ * ·) (show T = Optimize.spectral d d.val from d.factor)).trans
        ((Optimize.spectral_mul d _ _).trans (by simp only [pow_succ]))
  rw [h,Optimize.spectral,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply]

theorem sew_power (A : J → Matrix I I ℝ) (d : Resolution T) (g : ℕ) :
    sew A (T^g) = ∑ k, (d.val k ^ g) • (mode A d k ⊗ₖ mode A d k) := by
  ext ⟨a,b⟩ ⟨c,e⟩
  simp only [sew,mode,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,kronecker_apply,
    entry_power d,Finset.sum_mul,Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

variable [Fintype I] [DecidableEq I]

def Bound (A : J → Matrix I I ℝ) (B : ℝ) : Prop :=
  ∀ Z : Matrix I I ℝ, ‖Z‖ ≤ 1 → ∑ i, (A i * Z).trace ^ 2 ≤ B

theorem Bound.nuclear_sq (h : Bound A B) (d : Resolution T)
    (hρ : 0 < ρ) (hz : 0 < z) (g : ℕ) (k : J) :
    nuclear (reading A d ρ z g k) ^ 2 ≤ ρ^g / z * B := by
  obtain ⟨Z,hZ,he⟩ := trace_attain (reading A d ρ z g k)
  have hn : ∑ i, d.U i k ^ 2 = 1 := by
    have hl := congrArg (fun W : Matrix J J ℝ => W k k) d.left
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,pow_two,Matrix.one_apply_eq] using hl
  have hs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => d.U i k) (fun i => (A i * Z).trace)
  rw [hn,one_mul] at hs
  rw [← he,reading,Matrix.smul_mul,trace_smul,smul_eq_mul,mul_pow,
    Real.sq_sqrt (div_nonneg (pow_nonneg hρ.le _) hz.le)]
  unfold mode
  simp only [Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hs.trans (h Z hZ)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board
end
