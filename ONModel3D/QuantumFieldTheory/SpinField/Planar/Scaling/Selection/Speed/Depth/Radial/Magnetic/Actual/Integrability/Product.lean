module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Moment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In a mixed product a high moment of the multiplier allows
one power of the small parameter to pay for the exceptional set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Finset PowerSeries UniqueCFT.Report
open Chain.Scale.Report.Gain.Carrier.Balance
open Update.Fibre (weaken product power response raw division denominator moment)
open scoped Classical

variable {X I : Type} [Fintype X] {q : Law X} {f g E : X → ℝ}
    {k n j t : ℕ} {M D L a : ℝ}

theorem cut (ha : 0 < a) (hD : 0 < D) (t : ℕ) (x y : ℝ) :
    a * D^t * |x*y| ≤ D^(t+1) * |x| + a^(t+1) * |x*y^(t+1)| := by
  rcases le_total (a*|y|) D with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [abs_mul,pow_succ]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h (abs_nonneg x)) (pow_nonneg hD.le t) |>.trans_eq
        (mul_assoc _ _ _).symm)
    ring
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have h₀ := pow_le_pow_left₀ hD.le h t
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ ha.le)
    (abs_nonneg (x*y))).trans_eq ?_
  rw [mul_pow,abs_mul,abs_mul,abs_pow,pow_succ,pow_succ]
  ring

theorem mean_le (h : Moment q 1 M f) : q.mean (fun x => |f x|) ≤ M := by
  simpa only [pow_one] using h.bound

theorem small_product (ha : 0 < a) (hD : 0 < D)
    (hx : Moment q 2 M f) (hs : Moment q 1 (a^(t+1)*M) f)
    (hy : Moment q (2^(t+1)*2) D g) :
    Moment q 1 (a^t*(2*M*D)) (fun x => f x*g x) := by
  have hm := hx.nonneg
  refine ⟨by positivity,?_⟩
  simp only [pow_one]
  apply le_of_mul_le_mul_left _ (show 0 < a*D^t by positivity)
  have he := q.mean_mono fun x => cut ha hD t (f x) (g x)
  rw [Law.mean_const_mul,Law.mean_add,Law.mean_const_mul,Law.mean_const_mul] at he
  refine he.trans ((add_le_add
    (mul_le_mul_of_nonneg_left (mean_le hs) (by positivity))
    (mul_le_mul_of_nonneg_left (mean_le (product hx (power hy))) (by positivity))).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
