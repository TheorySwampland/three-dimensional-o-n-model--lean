module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Charge
public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Degree
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Differentiate the product of the endpoint amplitudes and remove
the extra opposite pair used in a tagged first step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return

open StatisticalMechanics PhaseDiagram
open NonGaussian.Bridge Sector
open XY (evaluation coefficient)
open XY.Current (ratePower monomial)

variable {V E : Type} [Fintype V] [Fintype E] (g : NonGaussian.Bridge.Graph V E)

open Filter
open scoped Topology

theorem sqrt_power (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => Real.sqrt u ^ k) (k * Real.sqrt t ^ k / (2 * t)) t := by
  refine (((hasDerivAt_id' t).sqrt ht.ne').pow k).congr_deriv ?_
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel,pow_succ]
    have hp := Real.sqrt_pos.mpr ht
    field_simp
    nlinarith only [Real.sq_sqrt ht.le]

variable [DecidableEq V]

theorem amplitude_deriv (l : V → ℕ) (q : V → ℝ) (x : V) (hx : 0 < q x) :
    HasDerivAt (fun t => ratePower (Real.sqrt ∘ Function.update q x t) l)
      (l x * ratePower (Real.sqrt ∘ q) l / (2 * q x)) (q x) := by
  let b := ∏ y ∈ Finset.univ.erase x, Real.sqrt (q y) ^ l y
  have he (t : ℝ) :
      ratePower (Real.sqrt ∘ Function.update q x t) l = Real.sqrt t ^ l x * b := by
    rw [ratePower,← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
    simp only [Function.comp_apply,Function.update_self]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun y hy => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hy).1])
  have h0 := he (q x)
  rw [Function.update_eq_self] at h0
  simp only [he,h0]
  exact ((sqrt_power (l x) hx).mul_const b).congr_deriv (by ring)

theorem remove {w f : ℝ → ℝ} {p n S t : ℝ} (ht : 0 < t) (hp : 0 < w t)
    (hw : HasDerivAt w ((p + n) * w t / (2 * t)) t)
    (hf : HasDerivAt (fun u => w u * (u * f u)) ((n+1) * (w t * f t) + w t * S) t) :
    HasDerivAt f ((S - (p-n) * f t / 2) / t) t := by
  have hd := hf.fun_div (hw.fun_mul (hasDerivAt_id' t)) (mul_pos hp ht).ne'
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · field_simp
    ring
  · filter_upwards [hw.continuousAt.eventually_ne hp.ne',eventually_ne_nhds ht.ne'] with u hu hu'
    rw [← mul_assoc,mul_div_cancel_left₀ _ (mul_ne_zero hu hu')]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return
end
