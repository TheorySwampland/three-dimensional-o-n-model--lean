module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Window.Cancel
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Background
public import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The reverse mean-value estimate used in growth/stop.md (2).
At a given entrance only the interior kernel needs lower bounds and a
column sum estimate. The outer leg may have arbitrarily small response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.History

open Bridge
open scoped ENNReal

variable {I E : Type} {A D : Finset I} {m C : ℝ} {w : I}

/-- Sum the reciprocal-weight estimate of interior/trial.md (2) over
the original terminal cell A, keeping the enlarged cell D in the first
moment. No division by the mass at the exterior vertex is needed. -/
theorem thick_of_weighted {K : I → I → ℝ} (hA : A.Nonempty)
    (hw : ∀ y ∈ A, Window.Weighted K y w) (hn : ∀ x y, 0 ≤ K x y)
    (hm : 0 < m) (hC : 0 ≤ C)
    (hl : ∀ y ∈ A, ∀ x ∈ D, m ≤ K y x)
    (hu : ∀ y ∈ D, (∑ x ∈ D, K x y) ≤ C * (m * A.card)) :
    (∑ x ∈ D, K x w) ≤ 4 * C * ∑ y ∈ A, K y w := by
  have hc : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hb := Finset.sum_le_sum (s := A) fun y hy =>
    (hw y hy).cancel hn D hm (by positivity : 0 ≤ C * (m * A.card)) (hl y hy) hu
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hb
  apply le_of_mul_le_mul_left _ (mul_pos hc hm)
  rw [mul_assoc]
  exact hb.trans_eq (by ring)

variable [Fintype I] [Fintype E] {g : Graph I E} {q : I → ℝ}

/-- In the unmodified region the zero-background kernel is the ordinary
response. At the active vertex the external radius remains a common factor. -/
theorem thick_response_of_weighted (hA : A.Nonempty) (hAD : A ⊆ D)
    (hint : ∀ x ∈ D, q x = 1)
    (hw : ∀ y ∈ A, Window.Weighted (Switch.background g (g.weaken q) 1) y w)
    (hm : 0 < m) (hC : 0 ≤ C)
    (hl : ∀ y ∈ A, ∀ x ∈ D, m ≤ response g q y x)
    (hu : ∀ y ∈ D, (∑ x ∈ D, response g q x y) ≤ C * (m * A.card)) :
    (∑ x ∈ D, ENNReal.ofReal (response g q w x)) ≤
      ENNReal.ofReal (4 * C) * ∑ y ∈ A, ENNReal.ofReal (response g q w y) := by
  let K := Switch.background g (g.weaken q) 1
  have hi (x) (hx : x ∈ D) (y) (hy : y ∈ D) : response g q x y = K x y := by
    simp only [K, Switch.background_one, response, hint x hx, hint y hy, Real.sqrt_one,
      one_mul]
  have he (x) (hx : x ∈ D) : response g q w x = Real.sqrt (q w) * K x w := by
    rw [response_comm]
    simp only [K, Switch.background_one, response, hint x hx, Real.sqrt_one, one_mul]
  have hb : (∑ x ∈ D, K x w) ≤ 4 * C * ∑ y ∈ A, K y w := by
    refine thick_of_weighted hA hw (Switch.background_nonneg g (g.weaken_nonneg q) 1)
      hm hC ?_ ?_
    · intro y hy x hx
      exact (hl y hy x hx).trans_eq (hi y (hAD hy) x hx)
    · intro y hy
      exact le_trans (Finset.sum_le_sum fun x hx => (hi x hx y hy).symm.le) (hu y hy)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => response_nonneg g q w x),
    ← ENNReal.ofReal_sum_of_nonneg (fun x _ => response_nonneg g q w x),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.sum_congr rfl he,
    Finset.sum_congr (s₁ := A) rfl (fun x hx => he x (hAD hx)), ← Finset.mul_sum,
    ← Finset.mul_sum, mul_left_comm (4 * C)]
  exact mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.History
end
