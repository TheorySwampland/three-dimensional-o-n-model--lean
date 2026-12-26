module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial.Pair

/-! On the selected coordinate the payment uses the centered observation and its predicted center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial

open MeasureTheory Moderate Moderate.Sweep Scan
open scoped Classical

variable {T C : Type} [Fintype T] [DecidableEq T] {R m : ℕ}

variable {V : Test T C R m} {ω : Tape T R} {z : Sample T C}

variable [DecidableEq C] {D : Data (Vertex T) C} {h K : ℝ} {d : Index T R m}

namespace Test

variable {x : T} {i : Slot T R}

theorem gradient_zero (h : ∀ x, V.axis x ≠ (V.scheme ω).coord d) : V.gradient ω d z = 0 := by
  have ht (j) : V.coord j ≠ (V.scheme ω).coord d := h _
  simp [gradient, slope, h, ht]

theorem leading (hz : (V.scheme ω).coord d = V.axis x) :
    ∑ y, (if V.axis y = (V.scheme ω).coord d then 2 * V.Y y z else 0) = 2 * V.Y x z := by
  simp [hz,axis]

theorem only_decision (hV : V.Valid) (hc : (V.scheme ω).coord d = V.coord i)
    (hs : z ∈ V.stop ω i) : V.gradient ω d z =
      2 * V.Y (V.plan.site i) z + V.slope ω d i z := by
  unfold gradient
  rw [leading (x := V.plan.site i) hc]
  congr 1
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hji => ?_
  rw [slope]
  split
  · rename_i hj
    have hp : V.place j = V.place i := congrArg Prod.fst (hj.trans hc)
    have ht : z ∉ V.live ω d j :=
      fun h => hji (hV.unique ω z j i hp h.2.2 hs)
    rw [Set.indicator_of_notMem ht, mul_zero]
  · rfl

theorem first_gradient (hV : V.Valid) (hz : z ∈ V.pick ω i) :
    V.gradient ω (start i 0) z =
      2 * V.center ω i z + 2 / V.price i * (V.Y (V.plan.site i) z - V.center ω i z) := by
  rw [only_decision hV (i := i) rfl hz.1]
  have hw : z ∈ V.live ω (start i 0) i := ⟨le_rfl,hz,hz.1⟩
  rw [slope,ite_eq_left (show V.coord i = (V.scheme ω).coord (start i 0) from rfl),
    Set.indicator_of_mem hw,multiplier,ite_eq_left hz.2]
  ring

theorem failed_gradient (hV : V.Valid) {u : Position T} (hz : z ∈ V.rest ω (vertex u))
    (hs : z ∈ V.stop ω i) (he : V.place i = vertex u) :
    V.gradient ω (last u 0) z = 2 * V.center ω i z := by
  have hc : (V.scheme ω).coord (last u 0) = V.coord i := Prod.ext he.symm rfl
  have hw : z ∈ V.live ω (last u 0) i := ⟨(start_lt_last ..).le,hz,hs⟩
  have hb : V.plan.bit ω i ≠ true := fun h => hz i he ⟨hs,h⟩
  rw [only_decision hV hc hs,slope,ite_eq_left hc.symm,
    Set.indicator_of_mem hw,multiplier,ite_eq_right hb]
  ring

end Test

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial
end
