module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Operation

/-! The recursion in insertion depth commutes with evaluation
in the external Taylor variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Acceleration.Bundle (Sheet get repeatAlong)
open Letter.Period.Magnetic.Recovery.Local
variable {t C : ℝ} {n k : ℕ}

open Start (Operation Recipe)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {l i : ℕ}


structure Represents (R : ℕ → Recipe V G E) (T : Recipe V G E) (t : ℝ) : Prop where
  seed : ∀ l, (R 0).seed l = T.seed l
  read : ∀ n k, (R 0).read n k = T.read n k
  relax : ∀ n k, ((R 0).run n).relax k = (T.run n).relax k
  bound : ∀ n k i, ∃ C, ∀ r, ‖((R r).run n).insert k i‖ ≤ C
  exact : ∀ n k i v, HasSum (fun r => (t/2)^r • ((R r).run n).insert k i v)
    ((T.run n).insert k i v)

variable [CompleteSpace G] {R : ℕ → Recipe V G E} {T : Recipe V G E}
    (h : Represents R T t) (ht : ‖t‖ < 1)
include h ht

theorem evaluate_jet (n k i : ℕ) (v : Fin l → V) :
    evaluate G t (((recipe R).run n).jet ((recipe R).seed l) k i v) =
      (T.run n).jet (T.seed l) k i v := by
  induction k generalizing i with
  | zero =>
    simp only [Operation.jet]
    split
    · change evaluate G t (put G ((R 0).seed l v)) = _
      rw [put_eval ht,h.seed]
    exact map_zero _
  | succ k ih =>
    rw [Operation.jet_successor,Operation.jet_successor,map_add,map_smul,map_sum]
    apply congrArg₂ (· + ·)
    · refine congrArg (_ • ·) ?_
      exact (map_eval ht _ _).trans (by rw [h.relax,ih])
    refine sum_congr rfl fun j _ => ?_
    obtain ⟨C,hc⟩ := h.bound n k j
    exact (insert_eval ht hc (h.exact n k j) _).trans (by rw [ih])

theorem evaluate_series [CompleteSpace E] (n : ℕ) (s : ℝ) (v : V) :
    evaluate E t ((recipe R).series n (fun _ => (s,v))) = T.series n (fun _ => (s,v)) := by
  rw [Recipe.series_eval,Recipe.series_eval,map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [map_smul,map_sum]
  refine congrArg (_ • ·) (sum_congr rfl fun k _ => ?_)
  rw [map_smul]
  refine congrArg (_ • ·) ?_
  exact (map_eval ht ((R 0).read n k) _).trans (by rw [h.read,evaluate_jet h ht])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor
end
