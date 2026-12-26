module

public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Functional
import Mathlib.Tactic

/-! A positive contraction with P steps of damping absorbs k powers of its first difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic

open PhaseDiagram.Decay.Deficit Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {I : Type} [Fintype I] [DecidableEq I] {D Q U : Matrix I I ℝ} {P k m : ℕ}

theorem scalar_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hP : 0 < P) (k : ℕ) :
    x ^ P * (1-x) ^ k ≤ (k / (P : ℝ)) ^ k := by
  have he : x ≤ Real.exp (-(1-x)) := by linarith [Real.add_one_le_exp (-(1-x))]
  have ht : 0 ≤ 1-x := sub_nonneg.mpr hx'
  by_cases hk : k = 0
  · rw [hk, pow_zero, pow_zero, mul_one]
    exact pow_le_one₀ hx hx'
  have hkr : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hpr : 0 < (P : ℝ) := by exact_mod_cast hP
  let z := (P : ℝ) * (1-x) / k
  have hz : Real.exp (-z) * (1-x) ≤ k / (P : ℝ) := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), ← mul_div_assoc,
      le_div_iff₀ hpr, mul_comm (1-x)]
    exact (div_le_iff₀ hkr).mp (show z ≤ Real.exp z by linarith [Real.add_one_le_exp z])
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx he P) (pow_nonneg ht k)).trans ?_
  rw [← Real.exp_natCast_mul,
    show (P : ℝ) * -(1-x) = k * -z by dsimp [z]; field_simp,
    Real.exp_natCast_mul, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le ht) hz k

theorem buffer_left (hD : D.PosSemidef) (hn : ‖D‖ ≤ 1) (hP : 0 < P) (k : ℕ) :
    ‖D ^ P * (1-D) ^ k‖ ≤ (k / (P : ℝ)) ^ k := by
  rw [pow_eq hD.isHermitian, sub_eq hD.isHermitian, func_pow, Schatten.func_mul]
  refine norm_func_le hD.isHermitian _ (by positivity) fun i => ?_
  have h₀ := hD.eigenvalues_nonneg i
  have h₁ := (eigenvalue_le hD i).trans hn
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg h₀ P) (pow_nonneg (sub_nonneg.mpr h₁) k))]
  exact scalar_bound h₀ h₁ hP k

theorem buffer_right (hD : D.PosSemidef) (hn : ‖D‖ ≤ 1) (hP : 0 < P) (k : ℕ) :
    ‖(1-D) ^ k * D ^ P‖ ≤ (k / (P : ℝ)) ^ k := by
  have h : Commute D (1-D) := (Commute.one_right D).sub_right (Commute.refl D)
  rw [← (h.pow_pow P k).eq]
  exact buffer_left hD hn hP k

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic
end
