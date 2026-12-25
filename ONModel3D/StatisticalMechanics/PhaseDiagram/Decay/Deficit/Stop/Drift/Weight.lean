module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Start
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Cross
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair.Mixed
import Mathlib.Algebra.Order.Star.Real

/-! At fixed order and volume, storing the endpoints does not increase the total squared
weight. This allows entrywise estimates on the mixed remainder independently of the number of
phases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Matrix Finset

namespace Schatten

variable {n X : Type} [Fintype n] [DecidableEq n]

/-- A bounded kernel against two weight vectors. -/
theorem raise_norm_le {e : n → ℕ} {c c' : n → ℝ} {p : n → X} (k : ℕ) {D : X → X → ℝ}
    {w d : ℝ} (hc : ∑ a, c a ^ 2 ≤ w) (hc' : ∑ a, c' a ^ 2 ≤ w)
    (hd : 0 ≤ d) (hD : ∀ a b, k < e a → k < e b → |D (p a) (p b)| ≤ d) :
    norm 2 (raise e c c' p k D) ≤ w * d := by
  have h0 : 0 ≤ ∑ a, c a ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hw := h0.trans hc
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hw hd) ?_
  rw [norm_two_sq, mul_pow, sq w]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul hc hc'
    (sum_nonneg fun _ _ => sq_nonneg _) hw) (sq_nonneg d))
  rw [sum_mul_sum, sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [sum_mul]
  refine sum_le_sum fun b _ => ?_
  rw [raise, of_apply]
  split_ifs with h
  · rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((hD a b h.1 h.2).trans (le_abs_self _)))
      (by positivity)
  · rw [zero_pow two_ne_zero]; positivity

end Schatten

namespace Endpoint

variable {V : Type} [Fintype V] [DecidableEq V] {K m J L T : ℕ} {H : V → ℕ} {A v : ℝ}

/-- The squared weights before adding the independent endpoints. -/
def totalSquare (J : ℕ) (A : ℝ) (L T : ℕ) (H : V → ℕ) (v : ℝ) : ℝ :=
  ∑ r : Fin (J+1), ∑ x : Fin r → V, square A L T H v x

omit [DecidableEq V] in
theorem totalSquare_nonneg (hv : 0 < v) : 0 ≤ totalSquare J A L T H v :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => square_nonneg hv _


theorem labelWeight_sq_le (site : Fin K → V) (m : ℕ) (hv : 0 < v) (I : Option (Set V)) :
    ∑ a : Cell J K V, labelWeight site m A L T H v I a ^ 2 ≤ totalSquare J A L T H v := by
  rw [totalSquare, Fintype.sum_sigma]
  refine sum_le_sum fun r _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun x _ => ?_
  have h1 := mul_le_of_le_one_right (square_nonneg (A := A) (L := L) (T := T) (H := H) hv x)
    (sum_mass_le (site := site) (m := m) x)
  rw [mul_sum] at h1
  refine le_trans (sum_le_sum fun j _ => ?_) h1
  rw [labelWeight]
  split_ifs
  · exact (coef_sq hv _).le
  · rw [zero_pow two_ne_zero]
    exact mul_nonneg (square_nonneg hv _) (mass_nonneg _ _)

end Endpoint

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
