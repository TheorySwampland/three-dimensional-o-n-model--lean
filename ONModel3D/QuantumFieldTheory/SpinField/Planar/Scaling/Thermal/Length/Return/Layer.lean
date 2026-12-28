module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layer.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layer.Twin.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layer.Probe

/-! Sum the one-layer replacements in their geometric order. The
total error is bounded by the sum of the squared individual costs
even when the doses have different signs on different layers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layer

open Collision (State)
open Collision.Replica
open Collision.Replica.Free (Dose Legs)
open Collision.Replica.Layer (Ordered Signed Access read advance penalty)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {f : K → Dose}
    {A T η : ℝ} {B m : K → ℝ} {a b : Site → ℝ} {P N : Legs} {d : ℕ}

omit [Fintype K] in
private theorem sum_layers (R : Finset K → ℝ) (s : Finset K) :
    R s - R ∅ = ∑ j ∈ s, (R (insert j (s.filter (· < j))) - R (s.filter (· < j))) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert j s hj ih =>
    have hn : j ∉ s := fun he => (hj j he).false
    have he : (insert j s).filter (· < j) = s := by
      rw [Finset.filter_insert, ite_eq_right (lt_irrefl j)]
      exact Finset.filter_true_of_mem hj
    rw [Finset.sum_insert hn, he, ← sub_add_sub_cancel (R (insert j s)) (R s) (R ∅), ih]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun k hk => ?_)
    rw [Finset.filter_insert, ite_eq_right (hj k hk).not_gt]

/-- The linear perturbation of each layer is measured after inserting
all its predecessors from the same subfamily. -/
theorem Ordered.cumulative (h : Ordered ν |f| A B m T η) (hν : Active ν)
    (hf : Signed f) (he : Access ν |f| A B a b P N) (hp : P.length ≤ d) (hn : N.length ≤ d)
    (s : Finset K) :
    |read ν f s P N - read ν f ∅ P N -
      ∑ j ∈ s, (advance ν f (s.filter (· < j)) j P N - read ν f (s.filter (· < j)) P N)| ≤
      penalty d T * (∑ j ∈ s, (m j)^2) * Probe.load a b P N := by
  have ht := sum_layers (fun u => read ν f u P N) s
  rw [ht, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [sub_sub_sub_cancel_right]
  exact h.step_active hν hf he hp hn (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layer
