module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Touch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source.Field

/-! The entrance event before the first field visit. Starting on the
target accepts every continuation. From another vertex a physical
first jump leaves exactly the same test on the suffix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Reach

open StatisticalMechanics.Susceptibility.Average
open NonGaussian NonGaussian.Bridge
open Scaling.Thermal.Length
open scoped ENNReal Classical

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (R : Rotor V E) (B : Finset V)

/-- Include the vacuum factor so that a jump uses its bare rate. -/
def mass (x : V) (q : Option V → ℝ) : ℝ≥0∞ :=
  Weak.reach R.graph q (some x) none (Source.physical (fun i => i ∈ B)) *
    ENNReal.ofReal (vacuum R.graph q)

theorem on_target {x : V} (hx : x ∈ B) {q : V → ℝ} (hq : 0 ≤ q) :
    mass R B x (Rotor.extend q) = ENNReal.ofReal (R.M x q) := by
  let A := Source.physical (fun i => i ∈ B)
  have hm (v : List (Option V)) : Weak.priorMark none A (some x :: v) = 1 :=
    ite_eq_left (.inl hx)
  have he : Weak.reach R.graph (Rotor.extend q) (some x) none A =
      ENNReal.ofReal (response R.graph (Rotor.extend q) (some x) none) := by
    rw [Weak.reach, tested_cons, ← ordinary_total _ (Rotor.extend_nonneg hq), ordinary_cons_sum]
    simp only [hm, one_mul]
  change Weak.reach _ _ _ _ A * _ = _
  rw [he, Rotor.M, source_eq, ENNReal.ofReal_mul (vacuum_pos _ _).le, mul_comm]

private theorem physical_step {x : V} (hx : x ∉ B) (q : Option V → ℝ) :
    (∑ y : V, arrival R.graph q (some x) (some y) [some x] (fun t =>
      Weak.reach R.graph (t 0) (some y) none (Source.physical (fun i => i ∈ B)))) ≤
    Weak.reach R.graph q (some x) none (Source.physical (fun i => i ∈ B)) := by
  let A := Source.physical (fun i => i ∈ B)
  have hm (v : List (Option V)) :
      Weak.priorMark none A (some x :: v) = Weak.priorMark none A v := by
    simp only [Weak.priorMark, Height.First, show ¬ A (some x) from hx, false_or,
      ne_eq, reduceCtorEq, not_false_eq_true, true_and]
  rw [Weak.reach, tested_cons, tsum_list, Fintype.sum_option]
  refine le_trans ?_ le_add_self
  refine le_trans ?_ le_add_self
  refine Finset.sum_le_sum fun y _ => ?_
  change arrival _ _ _ _ _ (fun t => tested _ _ _ _ (Weak.priorMark none A)) ≤ _
  rw [← arrival_tested]
  refine tsum_le_tsum fun v => ?_
  exact le_of_eq (congrArg (· * _) (hm (some y :: v)).symm)

/-- A physical first step of the ghost graph. No hold at the new
endpoint has been integrated before the continuation test. -/
theorem step_le {x : V} (hx : x ∉ B) (q : Option V → ℝ) :
    (∑ y, ENNReal.ofReal (R.base.jump x y) *
        hold (some x) (fun t => mass R B y (t 0)) (initial q)) ≤ mass R B x q := by
  refine le_trans ?_ (mul_le_mul_left (physical_step R B hx q) (ENNReal.ofReal (vacuum R.graph q)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  have hz := (ENNReal.ofReal_pos.mpr (vacuum_pos R.graph q)).ne'
  simp only [arrival, List.cons_append, List.nil_append, List.head?_cons, ite_true,
    List.tail_cons, run_cons, Rotor.jump_some, ENNReal.div_mul_cancel hz
      ENNReal.ofReal_ne_top]
  exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Reach
