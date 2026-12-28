module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Delay
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! A subsequential reading on the whole time axis. Its offset is
unknown, while its increments are determined by the magnetic law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

/-- A bounded primitive with nonnegative radial speed. -/
structure Trace (f v : ℝ → ℝ) (C : ℝ) : Prop where
  bound : ∀ s, |f s| ≤ C
  nonneg : ∀ s, 0 ≤ v s
  integrable : ∀ a b, IntervalIntegrable v volume a b
  primitive : ∀ s, f s = f 0 + ∫ t in (0 : ℝ)..s, v t

namespace Delay

/-- The signed radial term is included at the original time. -/
def signal (D : Delay) (f v : ℝ → ℝ) (s : ℝ) : ℝ :=
  D.average f s - D.coefficient * v s

/-- Subtract the common upper bound so that increasing the endpoint
can only decrease the integral. -/
def balance (D : Delay) (f v : ℝ → ℝ) (C t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..max t 0, D.signal f v s - C

end Delay

namespace Trace

variable {f g v w : ℝ → ℝ} {C : ℝ}

theorem continuous (h : Trace f v C) : Continuous f := by
  have he : f = fun s => f 0 + ∫ t in (0 : ℝ)..s, v t := funext h.primitive
  exact he.symm ▸ (show Continuous (fun s => f 0 + ∫ t in (0 : ℝ)..s, v t) from
    continuous_const.add (intervalIntegral.continuous_primitive h.integrable 0))

theorem signal_le (h : Trace f v C) (D : Delay) (s : ℝ) : D.signal f v s ≤ C := by
  have he := D.average_le h.continuous (continuous_const (y := C)) s
    (fun t _ => (le_abs_self _).trans (h.bound t))
  rw [D.average_const] at he
  exact (sub_le_self _ (mul_nonneg D.positive.le (h.nonneg s))).trans he

theorem signal_integrable (h : Trace f v C) (D : Delay) (a b : ℝ) :
    IntervalIntegrable (D.signal f v) volume a b :=
  ((D.continuous_average h.continuous).intervalIntegrable a b).sub
    ((h.integrable a b).const_mul D.coefficient)

theorem continuous_balance (h : Trace f v C) (D : Delay) :
    Continuous (D.balance f v C) :=
  (intervalIntegral.continuous_primitive (f := fun s => D.signal f v s - C)
    (fun a b => (h.signal_integrable D a b).sub intervalIntegrable_const) 0).comp
    (continuous_id'.max continuous_const)

theorem antitone_balance (h : Trace f v C) (D : Delay) :
    Antitone (D.balance f v C) := by
  intro a b hab
  have hi (s t) : IntervalIntegrable (fun u => D.signal f v u - C) volume s t :=
    (h.signal_integrable D s t).sub intervalIntegrable_const
  rw [Delay.balance, Delay.balance, ← intervalIntegral.integral_add_adjacent_intervals
    (hi 0 (max a 0)) (hi _ (max b 0))]
  refine add_le_of_nonpos_right ?_
  rw [← neg_nonneg, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_nonneg (max_le_max hab le_rfl)
    (fun s _ => neg_nonneg.mpr (sub_nonpos.mpr (h.signal_le D s)))

theorem balance_eq (h : Trace f v C) (D : Delay) {t : ℝ} (ht : 0 ≤ t) :
    D.balance f v C t = (∫ s in (0 : ℝ)..t, D.average f s) -
      D.coefficient * (f t - f 0) - t * C := by
  rw [Delay.balance, max_eq_left ht,
    intervalIntegral.integral_sub (h.signal_integrable D 0 t) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  unfold Delay.signal
  rw [intervalIntegral.integral_sub ((D.continuous_average h.continuous).intervalIntegrable _ _)
      ((h.integrable 0 t).const_mul _),
    intervalIntegral.integral_const_mul, h.primitive t, add_sub_cancel_left]

/-- The difference of compared balances has no contribution from the
common upper bound. The speed terms integrate to the two endpoints. -/
theorem balance_sub (h : Trace f v C) (h' : Trace g w C) (D : Delay) {t : ℝ} (ht : 0 ≤ t) :
    D.balance f v C t - D.balance g w C t =
      (∫ s in (0 : ℝ)..t, D.average (fun u => f u - g u) s) -
        D.coefficient * ((f t - g t) - (f 0 - g 0)) := by
  simp_rw [D.average_sub h.continuous h'.continuous]
  rw [h.balance_eq D ht, h'.balance_eq D ht,
    intervalIntegral.integral_sub ((D.continuous_average h.continuous).intervalIntegrable _ _)
      ((D.continuous_average h'.continuous).intervalIntegrable _ _)]
  ring

/-- The coefficient of the unknown offset in a unit-time reading is one. -/
theorem eq_of_balance (h : Trace f v C) (h' : Trace g v C) (D : Delay)
    (he : D.balance f v C 1 = D.balance g v C 1) : f = g := by
  have hc : (fun u => f u - g u) = fun _ => f 0 - g 0 := by
    funext u
    rw [h.primitive u, h'.primitive u, add_sub_add_right_eq_sub]
  have hx := h.balance_sub h' D zero_le_one
  rw [he, sub_self, hc, show f 1 - g 1 = f 0 - g 0 from congrFun hc 1] at hx
  simp only [D.average_const, sub_self, mul_zero, sub_zero, intervalIntegral.integral_const,
    smul_eq_mul, one_mul] at hx
  funext u
  exact sub_eq_zero.mp ((congrFun hc u).trans hx.symm)

end Trace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
