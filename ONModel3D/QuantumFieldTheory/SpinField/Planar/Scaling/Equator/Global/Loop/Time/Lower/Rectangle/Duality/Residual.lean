module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Lagrange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Array.Functional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The residual after sparse interpolation is an analytically cancelling time filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Finset Light.Slab

/-- Subtract the target sample from its interpolation along the positive grid. -/
def residual (m H : ℕ) (l : ℤ) : (ℤ → ℂ) →ₗ[ℂ] ℂ where
  toFun f := (∑ j ∈ range (100*m+1), coeff m ((l : ℂ)/H) j * f (H*j : ℕ)) - f l
  map_add' f g := by
    simp only [Pi.add_apply,mul_add,sum_add_distrib,add_sub_add_comm]
  map_smul' c f := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring

theorem residual_apply (m H : ℕ) (l : ℤ) (f : ℤ → ℂ) :
    residual m H l f = (∑ j ∈ range (100*m+1), coeff m ((l : ℂ)/H) j * f (H*j : ℕ)) - f l :=
  rfl

theorem residual_cancellation {m H : ℕ} (hm : 0 < m) (hH : 4 ≤ H) {l : ℤ}
    (hl : l.natAbs ≤ 100*(H*m)) : Cancellation (H*m) H (residual m H l) := by
  have hH₁ : 1 ≤ H := by omega
  have hl' : l.natAbs ≤ 100*H*m := by simpa only [mul_assoc] using hl
  have hH' : (4 : ℝ) ≤ H := by exact_mod_cast hH
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmr : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hlarge : 4*(m : ℝ) ≤ (H : ℝ)*m := mul_le_mul_of_nonneg_right hH' hmr
  have hz := normalized_norm hH₁ hl'
  constructor
  · intro f B hB hf
    let z : ℂ := (l : ℂ)/H
    have hnodes (j : ℕ) (hj : j ∈ range (100*m+1)) : ‖f (H*j : ℕ)‖ ≤ B := by
      apply hf
      simpa only [Int.natAbs_natCast,mul_left_comm H 100 m] using
        (Nat.mul_le_mul_left H (Nat.le_of_lt_succ (mem_range.mp hj)))
    have hsum : ‖∑ j ∈ range (100*m+1), coeff m z j * f (H*j : ℕ)‖ ≤
        Real.exp (900*(m : ℝ))*B := by
      calc
        _ ≤ ∑ j ∈ range (100*m+1), ‖coeff m z j * f (H*j : ℕ)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ range (100*m+1), ‖coeff m z j‖*B := by
          exact sum_le_sum fun j hj => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hnodes j hj) (norm_nonneg _)
        _ ≤ _ := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (coefficient_sum hm hz) hB
    have htwo : 2 ≤ Real.exp (m : ℝ) := by linarith only [hm',Real.add_one_le_exp (m : ℝ)]
    have hexp : Real.exp (900*(m : ℝ)) + 1 ≤ Real.exp (310*(H*m : ℕ)) := by
      calc
        _ ≤ 2*Real.exp (900*(m : ℝ)) := by
          linarith only [Real.one_le_exp (show 0 ≤ 900*(m : ℝ) by positivity)]
        _ ≤ Real.exp (m : ℝ)*Real.exp (900*(m : ℝ)) :=
          mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
        _ ≤ _ := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          push_cast
          linarith only [hlarge,hmr]
    calc
      ‖residual m H l f‖ ≤ ‖∑ j ∈ range (100*m+1), coeff m z j * f (H*j : ℕ)‖ + ‖f l‖ :=
        norm_sub_le _ _
      _ ≤ Real.exp (900*(m : ℝ))*B + B := add_le_add hsum (hf l hl)
      _ = (Real.exp (900*(m : ℝ)) + 1)*B := by rw [add_mul,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hexp hB
  · intro f hf
    rw [residual_apply,norm_sub_rev]
    refine (sample_error_scaled hm hH₁ hl' ?_).trans ?_
    · simpa only [mul_assoc,Nat.cast_mul] using hf
    · apply Real.exp_le_exp.mpr
      push_cast
      nlinarith only [hlarge,hmr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
