module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial.Observation

/-! Measurability and boundedness of the estimator and each cost on the table cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial

open MeasureTheory Moderate Moderate.Sweep Scan
open scoped Classical

variable {T C : Type} [Fintype T] [DecidableEq T] {R m : ℕ}

variable {V : Test T C R m} {ω : Tape T R} {z : Sample T C}

namespace Test.Valid

variable {i j : Slot T R} {k l : Fin (m+1)} {u v : Position T}

omit [DecidableEq T] in
theorem tame_Y (V : Test T C R m) (x : T) : Tame (V.Y x) := .coordinate _

omit [DecidableEq T] in
theorem tame_target (V : Test T C R m) : Tame V.target :=
  Tame.sum _ fun x _ => (tame_Y V x).pow 2

theorem tame_delta (hV : V.Valid) (ω : Tape T R) (i : Slot T R) : Tame (V.delta ω i) := by
  have hy := tame_Y V (V.plan.site i)
  exact (((hy.pow 2).sub (((hV.coefficient ω i).const_mul 2).mul hy)).indicator
    (hV.measurable ω i)).const_mul _

theorem tame_guess (hV : V.Valid) (ω : Tape T R) : Tame (V.guess ω) :=
  (tame_target V).add (Tame.sum _ fun i _ => hV.tame_delta ω i)

theorem tame_visible (hV : V.Valid) (ω : Tape T R) (d : Index T R m) :
    Tame (V.visible ω d) := by
  unfold visible
  refine (tame_target V).add (Tame.sum _ fun i _ => ?_)
  by_cases h : start i 0 ≤ d
  · simp only [h,ite_true]
    exact hV.tame_delta ω i
  · simp only [ite_eq_right h]
    exact .const _

theorem tame_jump (hV : V.Valid) (ω : Tape T R) (i : Slot T R) :
    Tame (V.jumpCost ω i) :=
  (hV.bill ω i).indicator (hV.measurable ω i)

variable [DecidableEq C] {D : Data (Vertex T) C}

theorem tame_mean (hV : V.Valid) (hD : D.Valid) (ω : Tape T R) (i : Slot T R) :
    Tame (V.meanCost ω D i) :=
  ((hD.tame_mag _).mul ((hV.coefficient ω i).pow 2)).indicator (hV.measurable ω i)

theorem tame_base (hV : V.Valid) (hD : D.Valid) (ω : Tape T R) (x : T) :
    Tame (V.baseCost ω D x) := by
  have hs : MeasurableSet {z | ∃ i, V.place i = .inr x ∧ z ∈ V.stop ω i} := by
    simp only [Set.ofPred_exists]
    exact .iUnion fun i => (MeasurableSet.const _).inter (hV.measurable ω i)
  exact (hD.tame_mag (.inr x)).indicator hs.compl

theorem tame_reserve (hV : V.Valid) (hD : D.Valid) (ω : Tape T R) (x : T) :
    Tame (V.reserve ω D x) := by
  unfold reserve
  refine (hV.tame_base hD ω x).add (Tame.sum _ fun i _ => ?_)
  by_cases h : V.plan.site i = x
  · simp only [h,ite_true]
    exact hV.tame_mean hD ω i
  · simp only [ite_eq_right h]
    exact .const _

end Test.Valid

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial
end
