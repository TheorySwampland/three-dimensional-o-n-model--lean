module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Expand
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Tensor.Gram
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Stack.Push
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Factor

/-! At empty stack each layer samples its own endpoints and remote
block. The two marked lists retain their original layer labels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal

open Cloud (Stage spot sample site table atom tags_legs table_sample sample_append
  sample_map_atom sample_comm sample_const_mul sample_mul)
open Replica.Free (Dose Legs)
open Collision.Ring (Stack factor)
open Collision.Evolution (draw)
open Pole (remote)

variable {ν : State} {z : UnitFn} {Δ R : ℝ}

/-- Take the remote draw first, keeping the given marked sites fixed
between the positive and negative sample lists. -/
private theorem sheet (ν : State) (z : UnitFn) (n : ℕ) (A B C : List Dose) (P N : List Site) :
    (table ν z n (A ++ B ++ P.map atom) (N.map atom ++ C)).re =
      sample C (fun l => sample A (fun u => sample B (fun w =>
        site ν z n (u ++ w ++ P) (N ++ l)))) := by
  rw [table_sample]
  simp only [sample_append (N.map atom) C, sample_map_atom]
  rw [sample_comm _ C (fun p l => site ν z n p (N ++ l))]
  simp only [sample_append, sample_map_atom]

theorem draw_empty_at (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (z : UnitFn)
    (Γ : Ring.Gauge) (hr : 0 < R) (a : Stage) (P N : Legs) (i j p q l m : ℕ) :
    draw (spot (remote R) a) l m
      (fun L => Coupled.raw ν z Stack.empty a P (N ++ L) i j p q) =
      Γ.radial R ^ (l+m) *
        (bareAt ν z Γ R a P N true i p l * bareAt ν z Γ R a P N false j q m) := by
  have hf := Γ.positive hr
  unfold bareAt
  rw [pow_add, mul_mul_mul_comm (Γ.radial R ^ l) (Γ.radial R ^ m),
    mul_div_cancel₀ _ (pow_pos hf l).ne', mul_div_cancel₀ _ (pow_pos hf m).ne']
  simp only [Coupled.raw, draw, Stack.read_empty hν, Terminal.tags_append, tags_legs,
    Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, List.nil_append, List.append_nil,
    sample_const_mul, sample_mul, sheet]

theorem draw_empty (h : Regular ν z Δ) (hr : 0 < R) (a : Stage) (P N : Legs)
    (i j p q l m : ℕ) :
    draw (spot (remote R) a) l m
      (fun L => Coupled.raw ν z Stack.empty a P (N ++ L) i j p q) =
      factor Δ R ^ (l+m) *
        (bare ν z Δ R a P N true i p l * bare ν z Δ R a P N false j q m) :=
  draw_empty_at h.free z (Ring.homogeneous Δ) hr a P N i j p q l m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal
