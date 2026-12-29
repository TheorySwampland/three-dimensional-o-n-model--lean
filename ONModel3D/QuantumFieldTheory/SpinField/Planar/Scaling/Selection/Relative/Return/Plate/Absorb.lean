module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Absorb the main clock and the small-plate error. All masses
are unnormalised, so the comparison includes vanishing endpoints. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet

variable {C D ε η g u n T V A S G F J : ℝ}

theorem pointwise (hd : 0 < D) (he : 0 < ε) (hn : 0 ≤ n)
    (hA : 0 ≤ A) (h : n*T^2 ≤ A ∧ F = 0 ∨ F = 1) :
    4*D*ε*g*n*T ≤ 4*D*ε^2*g^2*n + ε*n*T^2 + D*A + 4*D^2*ε*g^2*n*F := by
  rcases h with ⟨ht,rfl⟩|rfl
  · linarith only [mul_le_mul_of_nonneg_left ht hd.le,
      mul_nonneg (mul_nonneg hd.le hn) (sq_nonneg (T-2*ε*g)),
      mul_nonneg (mul_nonneg he.le hn) (sq_nonneg T)]
  linarith only [mul_nonneg hd.le hA,
    mul_nonneg (mul_nonneg he.le hn) (sq_nonneg (T-2*D*g)),
    mul_nonneg (show 0 ≤ 4*D*ε^2*g^2 by positivity) hn]

theorem absorb (hd : 0 < D) (he : 0 < ε) (hn : 0 < n) (hg : 0 < g)
    (hG : 0 ≤ G) (hF : 0 ≤ F) (hu : 441*D^2*u ≤ 4*ε^2*g)
    (hp : 4*D*ε*g*n*S ≤ 4*D*ε^2*g^2*n*G + ε*n*V + D*A + 4*D^2*ε*g^2*n*F)
    (hv : V ≤ D*g*S) (ha : A ≤ 441*D^2*n*u*g*G) :
    S ≤ 4*ε*g*G + 2*D*g*F := by
  apply le_of_mul_le_mul_left _ (show 0 < 3*D*ε*g*n by positivity)
  linarith only [hp,mul_le_mul_of_nonneg_left hv (show 0 ≤ ε*n by positivity),
    mul_le_mul_of_nonneg_left ha hd.le,
    mul_le_mul_of_nonneg_right hu (show 0 ≤ D*n*g*G by positivity),
    show 0 ≤ D*ε^2*g^2*n*G by positivity,
    show 0 ≤ D^2*ε*g^2*n*F by positivity]

theorem weak_hit (hc : 0 < C) (hd : 0 < D) (hη : 0 < η)
    (hg : 0 < g) (hG : 0 ≤ G) (hF : 0 ≤ F)
    (hj : J^2 * g ≤ C * G * S) (he : 4*C*ε ≤ η^2)
    (hs : S ≤ 4*ε*g*G + 2*D*g*F) :
    J ≤ η*G + C*D/η*F := by
  rcases hG.eq_or_lt with h|h
  · rw [← h,mul_zero,zero_mul] at hj
    have hx : J ≤ 0 := by
      by_contra! hp
      exact (mul_pos (sq_pos_of_pos hp) hg).not_ge hj
    exact hx.trans (by positivity)
  have hb := hj.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have hu : J^2 ≤ η^2*G^2 + 2*C*D*G*F := by
    apply le_of_mul_le_mul_right _ hg
    linarith only [hb,mul_le_mul_of_nonneg_right he (show 0 ≤ g*G^2 by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*η*G by positivity)
  rw [mul_add,show 2*η*G*(C*D/η*F) = 2*C*D*G*F by field_simp]
  linarith only [hu,sq_nonneg (J-η*G)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet
