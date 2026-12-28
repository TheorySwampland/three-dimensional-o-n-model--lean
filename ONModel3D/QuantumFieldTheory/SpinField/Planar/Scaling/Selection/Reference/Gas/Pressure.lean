module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Difference
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-! The pressure of a real gas decomposes into connected contributions.
The coefficient of a given object set is computed entirely inside that
set. Deleting objects cancels exactly the unaffected contributions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas

open Finset Real
open scoped Classical

variable {I : Type*} (G : Gas I)

def pressure (a : I → ℝ) (s : Finset I) := log (G.partition a s)

def cluster (a : I → ℝ) := difference (G.pressure a)

def adjustment (a : I → ℝ) (s : Finset I) := exp (-G.cluster a s) - 1

def removedSets (s b : Finset I) := s.powerset \ (G.avoid s b).powerset

theorem affects {s b t : Finset I} :
    t ∈ G.removedSets s b ↔ t ⊆ s ∧ ∃ i ∈ t, ∃ j ∈ b, G.clash i j := by
  rw [removedSets,mem_sdiff,mem_powerset,mem_powerset,G.avoid_iff]
  simp only [Apart,not_and]
  push Not
  exact ⟨fun h => ⟨h.1,h.2 h.1⟩,fun h => ⟨h.1,fun _ => h.2⟩⟩

theorem sum_clusters (a : I → ℝ) (s : Finset I) :
    ∑ t ∈ s.powerset, G.cluster a t = G.pressure a s :=
  difference.total _ _

variable {G} {a w : I → ℝ} {s t : Finset I}

theorem Small.split (h : G.Small a w (s ∪ t)) (hs : s.Nonempty) (ht : t.Nonempty)
    (hd : G.Apart s t) : G.cluster a (s ∪ t) = 0 := by
  refine difference.separate _ hs ht hd.disjoint ?_
  intro u hu
  have he : G.Apart (u ∩ s) (u ∩ t) := hd.restrict inter_subset_right inter_subset_right
  have hz := he.factor a
  rw [← inter_union_distrib_left, inter_eq_left.mpr hu] at hz
  rw [pressure, hz, pressure, pressure, log_mul
    (h.restrict (inter_subset_left.trans hu)).nonzero
    (h.restrict (inter_subset_left.trans hu)).nonzero]

theorem Small.deleted (h : G.Small a w s) (b : Finset I) :
    G.partition a (G.avoid s b) =
      G.partition a s * ∏ t ∈ G.removedSets s b, (1 + G.adjustment a t) := by
  have hs := (h.restrict (G.avoid_subset s b)).positive
  have he : (∑ t ∈ G.removedSets s b, G.cluster a t) +
      G.pressure a (G.avoid s b) = G.pressure a s := by
    rw [removedSets, ← G.sum_clusters, sum_sdiff (powerset_mono.mpr (G.avoid_subset s b)),
      G.sum_clusters]
  have hd : G.partition a (G.avoid s b) = exp (G.pressure a (G.avoid s b)) :=
    (exp_log hs).symm
  have hh : G.partition a s = exp (G.pressure a s) := (exp_log h.positive).symm
  simp only [adjustment,add_sub_cancel,hd,hh]
  rw [← exp_sum, sum_neg_distrib, ← exp_add]
  exact congrArg exp (by linarith only [he])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas
