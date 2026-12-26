module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial.Decision

/-! The final reading pays the predicted center on failures and the ordinary mass on postponed sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial

open MeasureTheory Moderate Moderate.Sweep Scan
open scoped Classical

variable {T C : Type} [Fintype T] [DecidableEq T] {R m : ℕ}

variable {V : Test T C R m} {ω : Tape T R} {z : Sample T C}

variable [DecidableEq C] {D : Data (Vertex T) C} {h K : ℝ} {d : Index T R m}

namespace Test

variable (V : Test T C R m) {i : Slot T R} {x : T} {u : Position T}

theorem mean_nonneg (hD : D.Valid) (ω : Tape T R) (j : Slot T R) (z : Sample T C) :
    0 ≤ V.meanCost ω D j z :=
  Set.indicator_nonneg (fun _ _ => mul_nonneg (hD.mag_nonneg _ _) (sq_nonneg _)) _

theorem base_nonneg (hD : D.Valid) (ω : Tape T R) (x : T) (z : Sample T C) :
    0 ≤ V.baseCost ω D x z :=
  Set.indicator_nonneg (fun _ _ => hD.mag_nonneg _ _) _

theorem base_le_reserve (hD : D.Valid) (ω : Tape T R) (x : T) (z : Sample T C) :
    V.baseCost ω D x z ≤ V.reserve ω D x z :=
  le_add_of_nonneg_right <| Finset.sum_nonneg fun j _ =>
    ite_nonneg (V.mean_nonneg hD ω j z) le_rfl

theorem mean_le_reserve (hD : D.Valid) (ω : Tape T R) (x : T) (z : Sample T C)
    (i : Slot T R) (he : V.place i = .inr x) : V.meanCost ω D i z ≤ V.reserve ω D x z := by
  unfold reserve
  refine le_add_of_nonneg_of_le (V.base_nonneg hD ω x z) ?_
  refine le_trans (Eq.le ?_) (Finset.single_le_sum (f := fun j =>
      if V.plan.site j = x then V.meanCost ω D j z else 0)
    (fun j _ => ite_nonneg (V.mean_nonneg hD ω j z) le_rfl) (Finset.mem_univ i))
  exact (ite_eq_left (Sum.inr.inj he)).symm

end Test

namespace Test

variable {x : T} {u : Position T}

theorem open_gradient (hc : (V.scheme ω).coord d = V.axis x)
    (ht : ¬∃ i, V.place i = .inr x ∧ z ∈ V.stop ω i) :
    V.gradient ω d z = 2 * V.Y x z := by
  rw [gradient,leading hc,add_eq_left]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [slope]
  split
  · rename_i hi
    have hm : z ∉ V.live ω d i := fun hv => ht ⟨i,congrArg Prod.fst (hi.trans hc),hv.2.2⟩
    rw [Set.indicator_of_notMem hm,mul_zero]
  · rfl

theorem last_le (hV : V.Valid) (hD : D.Valid) (hz : z ∈ V.rest ω (vertex u))
    (he : vertex u = .inr x) (hC : Cube z) :
    D.mag (.inr x) z * (V.gradient ω (last u 0) z / 2) ^ 2 ≤ V.reserve ω D x z := by
  by_cases ht : ∃ i, V.place i = .inr x ∧ z ∈ V.stop ω i
  · obtain ⟨i,hi,hs⟩ := ht
    rw [failed_gradient hV hz hs (hi.trans he.symm), mul_div_cancel_left₀ _ two_ne_zero]
    refine le_trans ?_ (V.mean_le_reserve hD ω x z i hi)
    rw [meanCost,Set.indicator_of_mem hs,hi]
  · rw [open_gradient (V:=V) (ω:=ω) (d:=last u 0) (x := x) (Prod.ext he rfl) ht, mul_div_cancel_left₀ _ two_ne_zero]
    refine le_trans ?_ (V.base_le_reserve hD ω x z)
    rw [baseCost, Set.indicator_of_mem ht]
    exact mul_le_of_le_one_right (hD.mag_nonneg _ _) ((sq_le_one_iff_abs_le_one _).mpr (hC _))

end Test

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial
end
