module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.List.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Separate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Linear

/-! Each fixed bump family gives a positive table on all labels.
Passing only separated words to the limit preserves nonnegativity,
charge balance, and the two permutations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot

open Filter QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {P N P' N' : List (Point 2)} {a b : Point 2}

def approximate (μ : FieldLaw 2) (j : ℕ) : Stable.Data (Point 2) :=
  fun P N => moment μ (P.map fun x => Split.bump x j) (N.map fun x => Split.bump x j)

theorem approximate_result (h : Input ν S z μ Δ) (j : ℕ) :
    Stable.Result (approximate μ j) :=
  h.result_pair (fun x => Split.bump x j) (fun x => Split.bump x j)
    (fun x => (Split.bump_concentrates x).window j)
    (fun x => (Split.bump_concentrates x).window j)

theorem tendsto_approximate (h : Input ν S z μ Δ) (hi : (P ++ N).Nodup) :
    Tendsto (fun j => (approximate μ j P N).re) atTop (𝓝 (list ν z P N)) :=
  (Complex.continuous_re.tendsto _).comp (tendsto_list_bump h hi)

theorem nodup_pair (hi : (P ++ N).Nodup) (ha : a ∈ P) (hb : b ∈ N) :
    ([a] ++ [b]).Nodup := by
  simpa using (List.nodup_append.mp hi).2.2 a ha b hb

theorem list_nonneg (h : Input ν S z μ Δ) (hi : (P ++ N).Nodup) :
    0 ≤ list ν z P N :=
  ge_of_tendsto (tendsto_approximate h hi)
    (Eventually.of_forall fun j => (approximate_result h j).nonneg P N)

theorem list_vacuum (h : Input ν S z μ Δ) : list ν z [] [] = 1 := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_approximate h (P := []) (N := []) (by simp)) tendsto_const_nhds ?_
  exact Eventually.of_forall fun j => congrArg Complex.re (approximate_result h j).vacuum

theorem list_unbalanced (h : Input ν S z μ Δ) (hi : (P ++ N).Nodup) (hne : P.length ≠ N.length) :
    list ν z P N = 0 := by
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_approximate h hi) tendsto_const_nhds ?_
  exact Eventually.of_forall fun j =>
    congrArg Complex.re ((approximate_result h j).symmetric.neutral P N hne)

theorem list_comm (h : Input ν S z μ Δ) (hi : (P ++ N).Nodup) :
    list ν z P N = list ν z N P :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_approximate h hi)
    (tendsto_approximate h (List.perm_append_comm.nodup_iff.mp hi))
    (Eventually.of_forall fun _ => moment_re_comm μ _ _)

theorem list_perm (h : Input ν S z μ Δ) (hi : (P ++ N).Nodup)
    (hp : P.Perm P') (hn : N.Perm N') : list ν z P N = list ν z P' N' :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_approximate h hi)
    (tendsto_approximate h ((hp.append hn).nodup_iff.mp hi))
    (Eventually.of_forall fun j => congrArg Complex.re
      ((approximate_result h j).symmetric.perm hp hn))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot
end
