module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Uniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quadratic boxes suffice for every fixed linear slope. The finite initial segment is paid by the universal variation bound, uniformly over both laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Finset Reference
open Meet.Taylor (table)
open Joining.Transport (Near)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : ℕ → Letters A} {q : Letters A} {hp : ∀ i, Trace.Strict (μ i)}
    {hq : Trace.Strict q} {b P D : ℝ} {M : ℕ}

def LocalAt (hp : ∀ i, Trace.Strict (μ i)) (hq : Trace.Strict q) (b : ℝ) (M : ℕ) (P : ℝ) : Prop :=
  ∀ i n : ℕ, n ≤ (1+i)^2 →
    Near (table (μ i) (hp i) (box n)) (table q hq (box n)) (P*((b^M)⁻¹)^i)

namespace LocalAt

theorem two {I : Type} [Fintype I] (p q : Law I) : Near p q 2 := by
  apply Near.of_sum
  refine le_trans (b := ∑ i, (p.mass i + q.mass i)) (sum_le_sum fun i _ => ?_) ?_
  · simpa only [abs_of_pos (p.positive i),abs_of_pos (q.positive i)] using
      abs_sub (p.mass i) (q.mass i)
  rw [sum_add_distrib,p.total,q.total,one_add_one_eq_two]

def cost (b : ℝ) (M : ℕ) (P D : ℝ) := max P (2 * (b^M)^⌈D⌉₊)

theorem cost_pos (hP : 0 < P) (b D : ℝ) (M : ℕ) : 0 < cost b M P D :=
  hP.trans_le (le_max_left ..)

theorem at_slope (h : LocalAt hp hq b M P) (hb : 1 < b) (D : ℝ) :
    BoxesAt hp hq b M D (cost b M P D) := by
  intro i n hn R f hR hf
  have hb₀ : 0 < b := zero_lt_one.trans hb
  by_cases hi : i ≤ ⌈D⌉₊
  · refine Near.mono (two _ _) ?_ hR hf
    have ht : 2 * (b^M)^i ≤ cost b M P D :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ hb.le) hi)
        zero_le_two).trans (le_max_right ..)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ht
      (by positivity : 0 ≤ ((b^M)⁻¹)^i))
    rw [mul_assoc,← mul_pow,mul_inv_cancel₀ (by positivity),one_pow,mul_one]
  have hD : D ≤ 1+(i:ℝ) :=
    (Nat.le_ceil D).trans ((Nat.cast_le.mpr (le_of_not_ge hi)).trans
      (le_add_of_nonneg_left zero_le_one))
  have hN : n ≤ (1+i)^2 := hn.trans (Nat.ceil_le.mpr (by
    rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one,sq]
    exact mul_le_mul_of_nonneg_right hD (by positivity)))
  exact Near.mono (h i n hN) (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)) hR hf

theorem boxes (h : LocalAt hp hq b M P) (hb : 1 < b) (hP : 0 < P) :
    Boxes hp hq b M :=
  fun D _ => ⟨_,cost_pos hP b D M,h.at_slope hb D⟩

end LocalAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
