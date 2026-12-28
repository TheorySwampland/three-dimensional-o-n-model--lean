module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.General
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Raw
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Main

/-! On each mesh the free law is the one at that mesh's temperature.
The zero-stack factorization therefore applies before either limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Output

open Collision
open Cloud (Stage spot tags_legs sample_const_mul sample_mul)
open Replica.Free (Legs)
open Collision.Ring (Stack)
open Collision.Evolution (draw)
open Collision.Signal (bareAt contract couple field_draw sheet product_mul)
open Pole (remote)

variable {ν : State} {R : ℝ}

theorem draw_empty_at (hν : Active ν) (z : UnitFn)
    (Γ : Ring.Gauge) (hr : 0 < R) (a : Stage) (P N : Legs) (i j p q l m : ℕ) :
    draw (spot (remote R) a) l m
      (fun L => Coupled.raw ν z Stack.empty a P (N ++ L) i j p q) =
      Γ.radial R ^ (l+m) *
        (bareAt ν z Γ R a P N true i p l * bareAt ν z Γ R a P N false j q m) := by
  have hf := Γ.positive hr
  unfold bareAt
  rw [pow_add, mul_mul_mul_comm (Γ.radial R ^ l) (Γ.radial R ^ m),
    mul_div_cancel₀ _ (pow_pos hf l).ne', mul_div_cancel₀ _ (pow_pos hf m).ne']
  simp only [Coupled.raw, draw, Odd.read_empty hν, Terminal.tags_append, tags_legs,
    Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, List.nil_append, List.append_nil,
    sample_const_mul, sample_mul, sheet]

theorem field_empty_at (hν : Active ν) (z : UnitFn)
    (Γ : Ring.Gauge) {R : ℝ} (hr : 0 < R)
    (k : ℕ) (v w : ℝ × ℝ) (a : Stage) (P N : Legs) :
    Projection.field ν z Stack.empty k R v w a P N =
      Projection.unitAt Γ R k * contract k v w (bareAt ν z Γ R a P N) := by
  rw [field_draw, contract, ← mul_div_assoc, Finset.mul_sum]
  refine congrArg (· / (2:ℝ)^(2*(k+2))) (Finset.sum_congr rfl fun l hl => ?_)
  have he : l + (2*(k+2)-l) = 2*(k+2) :=
    Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
  simp only [draw_empty_at hν z Γ hr, he, product_mul, Projection.unitAt, couple]
  exact mul_left_comm _ _ _

theorem main_eq_at (hν : Active ν) (z : UnitFn)
    (Γ : Ring.Gauge) {R : ℝ} (hr : 0 < R)
    (k : ℕ) (v w : ℝ × ℝ) (a : Stage) (P N : Legs) :
    Projection.mainAt ν z Γ Stack.empty k R v w a P N =
      Projection.coefficient k * contract k v w (bareAt ν z Γ R a P N) := by
  rw [Projection.mainAt, Projection.scaleReading, field_empty_at hν z Γ hr, ← mul_assoc,
    div_mul_cancel₀ _ (Projection.unit_pos_at Γ hr k).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Output
