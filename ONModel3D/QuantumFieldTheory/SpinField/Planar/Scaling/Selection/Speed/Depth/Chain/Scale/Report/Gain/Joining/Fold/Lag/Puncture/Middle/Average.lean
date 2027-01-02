module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Tower.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Moment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use the two genuine marginal moments to control the cost of a joint prediction. The two outputs need not be independent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {I J Ω : Type} [Fintype I] [Fintype J] [Fintype Ω]
    {k n : ℕ} {a b z : ℝ} {q f g : I → ℝ} {v : I → Direction}

theorem paired (hq : ∀ i, 0 ≤ q i)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (hu : ∀ i, testNorm k 1 (v i) ≤ z * (f i * g i))
    (hm : ∑ i, q i * f i^(2*n) ≤ a^(2*n))
    (hn : ∑ i, q i * g i^(2*n) ≤ b^(2*n)) :
    ∑ i, q i * testNorm k 1 (v i)^n ≤ (z*(a*b))^n := by
  have hx := pow_nonneg hz n
  have hy := pow_nonneg ha n
  have hw := pow_nonneg hb n
  rw [Nat.mul_comm 2 n] at hm hn
  simp only [pow_mul] at hm hn
  have hc := WordJet.cauchy (X := fun i => f i^n) (Y := fun i => g i^n)
    hy hw (fun i _ => hq i) hm hn
  rw [mul_pow,mul_pow a]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc hx)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (z^n)]
  refine mul_le_mul_of_nonneg_left ?_ (hq i)
  simpa only [mul_pow] using pow_le_pow_left₀ (apply_nonneg ..) (hu i) n

theorem joint (Q : Model Ω) (P : Kernel Ω I) (T : Kernel Ω J)
    (u : I → Direction) (w : J → Direction) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : ∑ i, Q.charge P i * testNorm k 1 (u i)^(2*n) ≤ a^(2*n))
    (hn : ∑ i, Q.charge T i * testNorm k 1 (w i)^(2*n) ≤ b^(2*n)) :
    ∑ i, Q.charge (P.join T) i * testNorm k 1 (u i.1 * w i.2)^n ≤ (a*b)^n := by
  rw [← one_mul (a*b)]
  refine paired (f := fun i => testNorm k 1 (u i.1))
    (g := fun i => testNorm k 1 (w i.2)) (Q.charge_nonneg _)
    ha hb zero_le_one ?_ ?_ ?_
  · intro i
    rw [one_mul]
    exact map_mul_le_mul ..
  · rw [Fintype.sum_prod_type]
    simp only [← sum_mul,Q.left]
    exact hm
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [← sum_mul,Q.right]
  exact hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle
end
