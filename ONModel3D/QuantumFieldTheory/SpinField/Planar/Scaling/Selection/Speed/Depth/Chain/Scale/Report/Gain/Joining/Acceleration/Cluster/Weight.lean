module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each input support contributes its size less one to
the exponent. One half of the size pays for the output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster

open Filter
open scoped Topology


open scoped Classical
open Finset
variable {s d y : ℕ} {q C L ε : ℝ}

def price (q C : ℝ) (s d : ℕ) := C^s * ((q^2)^(s-d))⁻¹

theorem weight (hq : 1 ≤ q) (hC : 0 ≤ C) {k : ℕ}
    (h : 2*(y-1)+s ≤ k+2*(s-d)) :
    (q^2)^(y-1) * price q C s d ≤ q^k * (C/q)^s := by
  have hp := one_pos.trans_le hq
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq h) (pow_nonneg hC s)
  rw [pow_add,pow_add,pow_mul,pow_mul] at he
  unfold price
  rw [div_pow,← div_eq_mul_inv,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  convert he using 1 <;> ring

theorem usual (hq : 1 ≤ q) (hC : 0 ≤ C) (h : 2*y ≤ d+s) :
    (q^2)^(y-1) * price q C s d ≤ (q^3)^d * (C/q)^s := by
  rw [← pow_mul q 3 d]
  exact weight (s := s) (d := d) (y := y) (k := 3*d) hq hC (by omega)

theorem retained (hq : 1 ≤ q) (hC : 0 ≤ C) (h : 2*y ≤ s) (hs : 2 ≤ s) :
    (q^2)^(y-1) * price q C s 1 ≤ (C/q)^s := by
  simpa only [pow_zero,one_mul] using
    (weight (y := y) (s := s) (d := 1) (k := 0) hq hC (by omega))

theorem double (hq : 1 ≤ q) (hd : 0 < d) : 2 * (q^3)^d ≤ (2*q^3)^d := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hd.ne') (by positivity)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster
end
