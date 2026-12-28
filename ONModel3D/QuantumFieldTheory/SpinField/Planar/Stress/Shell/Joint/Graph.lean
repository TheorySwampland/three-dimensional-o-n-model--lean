module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Joint.Report

/-!
# Replacement of a graph across a pinned section

The two graphs agree on edges incident to the open region. The input
section absorbs all its remaining neighbors. Bonds on the source side
need not be the same in the two graphs.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

namespace Joint


variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {S T O : Finset I} {J L : E → ℝ} {x y : E → I} {F H : Table I}

omit [Fintype I] [DecidableEq I] in
theorem positive_graph (x y : E → I) (J : E → ℝ) :
    Positive (graphWeight x y J) :=
  ⟨continuous_graphWeight _ _ _, graphWeight_pos _ _ _⟩

/-- A marked observable is outside a finite region. -/
def Away (F : Table I) (O : Finset I) : Prop :=
  ∀ z w, (∀ i ∉ O, z i = w i) → F z = F w

omit [Fintype I] [DecidableEq I] in
theorem Reads.away (h : Reads F S) (hd : Disjoint S O) : Away F O :=
  fun _ _ he => h _ _ fun i hi => he i (Finset.disjoint_left.mp hd hi)

structure Agree (x y : E → I) (J L : E → ℝ) (O T : Finset I) : Prop where
  separate : Disjoint O T
  equal : ∀ e, x e ∈ O ∨ y e ∈ O → J e = L e
  neighbor : ∀ e, x e ∈ O ∨ y e ∈ O → J e ≠ 0 → x e ∈ O ∪ T ∧ y e ∈ O ∪ T

theorem Agree.test (h : Agree x y J L O T) (hs : S ⊆ O)
    (hf : Continuous F) (ha : Away F O)
    (hh : Continuous H) (hu : Reads H S) :
    average (graphWeight x y J) (fun z => F z * H z) =
      ∫ a, H a * average (graphWeight x y J)
        (fun b => F b * given S T (graphWeight x y L) a b) ∂XY.product I := by
  let P (e : E) := if x e ∈ O ∨ y e ∈ O then J e else 0
  have hp (e) (he : x e ∈ O ∨ y e ∈ O) : P e = J e := ite_eq_left he
  have hi (e) (he : P e ≠ 0) : x e ∈ O ∪ T ∧ y e ∈ O ∪ T := by
    have hm : x e ∈ O ∨ y e ∈ O := by
      by_contra hn
      exact he (ite_eq_right hn)
    exact h.neighbor _ hm ((hp e hm) ▸ he)
  have heq := given_graph x y hs h.separate L P hi (fun e he => (hp e he).trans (h.equal _ he))
  simp_rw [heq]
  refine test_given hs h.separate (positive_graph x y P)
    (continuous_graphWeight x y (J - P)) (continuous_graphWeight x y J) ?_ ?_ ?_ hf ha hh hu
  · intro z w hz
    exact graphWeight_congr _ _ _ fun e he => ⟨hz _ (hi e he).1, hz _ (hi e he).2⟩
  · intro z w hz
    refine graphWeight_congr _ _ _ fun e he => ?_
    have ho : ¬ (x e ∈ O ∨ y e ∈ O) := fun h => he (sub_eq_zero.mpr (hp e h).symm)
    exact ⟨hz _ (fun h => ho (.inl h)), hz _ (fun h => ho (.inr h))⟩
  · intro z
    rw [← graphWeight_add, add_sub_cancel]

theorem split_of_graph {K : Type} [Fintype K] {c : K → Channel I}
    (hd : DisjointArm c) (hdens : density c = graphWeight x y L)
    (h : Agree x y J L O (inputs c)) (hs : outputs c ⊆ O)
    (hf : Continuous F) (ha : Away F O) :
    Split c (graphWeight x y J) F := by
  refine ⟨hd, positive_graph _ _ _, hf, fun H hh hu => ?_⟩
  rw [hdens]
  exact h.test hs hf ha hh hu

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
