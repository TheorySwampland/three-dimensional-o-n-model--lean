module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside.Gaussian
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside.Refresh
import Mathlib.Tactic

/-! Two central Gaussian amplitudes and four leaf noises suffice for
the cutoff on one edge. A union bound charges their six tails. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside

open MeasureTheory Finset
open Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph N V E} {s L K : ℝ} {Y : Finset E} {F : Snapshot N V E → ℝ}

omit [Fintype V] [DecidableEq E] in
theorem measurableSet_safe (s L : ℝ) (e : E) :
    MeasurableSet {x : Snapshot N V E | Safe s L e x} := by
  simp only [Safe, Set.ofPred_and, Set.ofPred_forall]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) measurable_const
  have hm : Measurable (point (E := E)) := Convert.continuous_point.measurable
  exact MeasurableSet.iInter fun o => MeasurableSet.iInter fun l =>
    measurableSet_le (((measurable_pi_apply ((e,o),l)).comp (hm.comp measurable_snd)).norm)
      measurable_const

omit [DecidableEq E] in
theorem tail (G : Graph N V E) (hs : 0 < s) (hL : 0 ≤ L) (e : E) :
    (free G s).real {x | ¬ Safe s L e x} ≤
      12 * Real.exp (-(decay G.β) * L ^ 2) := by
  let C := 2 * Real.exp (-(decay G.β) * L ^ 2)
  let A (l : Bool) := {x : Snapshot N V E | L / 4 < ‖x.1.2 (e,l)‖}
  let B (j : Bool × Bool) := {x : Snapshot N V E |
    Real.sqrt s * L / 2 < ‖point x.2 ((e,j.1),j.2)‖}
  have ha (l : Bool) : (free G s).real (A l) ≤ C := by
    have hm : MeasurableSet {z : ℂ | L / 4 < ‖z‖} :=
      measurableSet_lt measurable_const measurable_norm
    exact ((center_preserving G s (e,l)).measureReal_preimage hm.nullMeasurableSet).le.trans
      (center_tail G.pos hL)
  have hb (j : Bool × Bool) : (free G s).real (B j) ≤ C := by
    have hm : MeasurableSet {z : ℂ | Real.sqrt s * L / 2 < ‖z‖} :=
      measurableSet_lt measurable_const measurable_norm
    exact ((leaf_preserving G s ((e,j.1),j.2)).measureReal_preimage hm.nullMeasurableSet).le.trans
      (leaf_tail G.β hs hL)
  have hu : {x : Snapshot N V E | ¬ Safe s L e x} ⊆ (⋃ l, A l) ∪ (⋃ j, B j) := by
    intro x hx
    by_contra hn
    have hh := not_or.mp hn
    apply hx
    exact ⟨fun l => le_of_not_gt fun ht => hh.1 (Set.mem_iUnion.mpr ⟨l, ht⟩),
      fun o l => le_of_not_gt fun ht => hh.2 (Set.mem_iUnion.mpr ⟨(o,l), ht⟩)⟩
  refine (measureReal_mono hu).trans ((measureReal_union_le _ _).trans ?_)
  refine (add_le_add ((measureReal_iUnion_fintype_le A).trans
    (sum_le_sum fun l _ => ha l)) ((measureReal_iUnion_fintype_le B).trans
    (sum_le_sum fun j _ => hb j))).trans_eq ?_
  simp [C]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside
end
