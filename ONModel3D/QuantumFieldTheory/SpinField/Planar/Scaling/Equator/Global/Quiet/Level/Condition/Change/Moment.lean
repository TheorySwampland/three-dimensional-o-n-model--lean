module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Change.Variation
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer a small mean of a nonnegative reading under an exponential
tilt, using a moment above one and a higher moment of the likelihood. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Change

open MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {P Q : Measure Ω} {F v : Ω → ℝ}
    {p q t A B C : ℝ}

private theorem point {x : ℝ} (hx : 0 ≤ x) (ht : 0 < t)
    (hpq : p.HolderConjugate q) (y : ℝ) :
    x * Real.exp y ≤ t*x + (x^p + Real.exp ((2*q)*y))/t := by
  have he : (Real.exp y ^ 2) ^ q = Real.exp ((2*q)*y) := by
    rw [sq,← Real.exp_add,← Real.exp_mul]
    ring_nf
  have hu : x * Real.exp y ^ 2 ≤ x^p + Real.exp ((2*q)*y) := by
    rw [← he]
    exact (Real.young_inequality_of_nonneg hx (sq_nonneg _) hpq).trans
      (add_le_add (div_le_self (by positivity) hpq.lt.le)
        (div_le_self (by positivity) hpq.symm.lt.le))
  rcases le_total (Real.exp y) t with h|h
  · rw [mul_comm x]
    exact (mul_le_mul_of_nonneg_right h hx).trans (le_add_of_nonneg_right (by positivity))
  refine le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ ht).mpr ?_)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.exp_pos y).le) hx).trans
    (by rwa [sq] at hu)

theorem Reweight.moment (h : Reweight P Q v) (hf : Measurable F) (hn : ∀ x, 0 ≤ F x)
    (hpq : p.HolderConjugate q) (ht : 0 < t)
    (hi : Integrable F P) (ha : (∫ x, F x ∂P) ≤ A)
    (hj : Integrable (fun x => F x ^ p) P) (hb : (∫ x, F x ^ p ∂P) ≤ B)
    (hk : Integrable (fun x => Real.exp ((2*q) * v x)) P)
    (hc : (∫ x, Real.exp ((2*q) * v x) ∂P) ≤ C) :
    (∫ x, F x ∂Q) ≤ t*A + (B+C)/t := by
  rw [h.formula F hf]
  have hs : Integrable (fun x => F x ^ p + Real.exp ((2*q) * v x)) P := hj.add hk
  calc
    _ ≤ ∫ x, t * F x + (F x ^ p + Real.exp ((2*q) * v x))/t ∂P :=
      integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (hn x) (Real.exp_pos _).le)
        ((hi.const_mul t).add (hs.div_const t)) (ae_of_all _ fun x => point (hn x) ht hpq (v x))
    _ ≤ _ := by
      rw [integral_add (hi.const_mul t) (hs.div_const t),integral_const_mul,integral_div,
        integral_add hj hk]
      exact add_le_add (mul_le_mul_of_nonneg_left ha ht.le)
        (div_le_div_of_nonneg_right (add_le_add hb hc) ht.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Change
end
