module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Delete.Average

/-!
# Transport by the ratio of observed marginals

A remote test sees the ratio on the observed coordinates only.
A local insertion may be retained whenever the two finite graphs
agree on the neighborhood on its side of a pinned interface.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

namespace Delete

open Joint

variable {I : Type} [Fintype I] [DecidableEq I] {S T O : Finset I}
    {V W F G H : Table I} {d : ℝ}

def ratio (S : Finset I) (W V : Table I) (z : I → Circle) : ℝ :=
  marginal S W z / marginal S V z

theorem ratio_positive (hw : Positive W) (hv : Positive V) (S : Finset I) :
    Positive (ratio S W V) :=
  ⟨(hw.margin S).cont.div (hv.margin S).cont fun z => ((hv.margin S).pos z).ne',
    fun z => div_pos ((hw.margin S).pos z) ((hv.margin S).pos z)⟩

theorem ratio_reads (S : Finset I) (W V : Table I) : Reads (ratio S W V) S :=
  fun z w h => congrArg₂ (· / ·) (reads_margin S W z w h) (reads_margin S V z w h)

theorem ratio_average (hw : Positive W) (hv : Positive V) (hf : Continuous F)
    (hr : Reads F S) :
    average W F = average V (fun z => ratio S W V z * F z) := by
  rw [← integral_marginal hw.cont hf hr, ← integral_marginal hv.cont
    ((ratio_positive hw hv S).cont.fun_mul hf) ((ratio_reads _ _ _).mul hr)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only [ratio]
  rw [mul_right_comm, div_mul_cancel₀ _ ((hv.margin S).pos z).ne', mul_comm]

variable {E : Type} [Fintype E] {x y : E → I} {J L : E → ℝ}

theorem ratio_local (ha : Agree x y J L O T) (ht : T ⊆ S) (hs : Disjoint S O)
    (hf : Continuous F) (hr : Reads F S) (hh : Continuous H) (hu : Reads H O) :
    average (graphWeight x y J) (fun z => F z * H z) =
      average (graphWeight x y L) (fun z =>
        ratio S (graphWeight x y J) (graphWeight x y L) z * F z * H z) := by
  have hL : Agree x y L L O T :=
    ⟨ha.separate, fun _ _ => rfl, fun e h h' =>
      ha.neighbor e h (by rwa [ha.equal e h])⟩
  have hv := positive_graph x y L
  have hw := positive_graph x y J
  have hq := ratio_positive hw hv S
  rw [ha.test (Finset.Subset.refl O) hf (hr.away hs) hh hu,
    hL.test (Finset.Subset.refl O) (hq.cont.fun_mul hf)
      (((ratio_reads _ _ _).mul hr).away hs) hh hu]
  refine integral_congr_ae (.of_forall fun a => ?_)
  have he := ratio_average hw hv (hf.fun_mul (continuous_given O T hv.cont hv.pos a))
    (hr.mul ((reads_given O T _ a).mono ht))
  dsimp only
  simpa only [mul_assoc] using congrArg (H a * ·) he

theorem ratio_shift (ha : Agree x y J L O T) (ht : T ⊆ S) (hs : Disjoint S O)
    (hh : Continuous H) (hu : Reads H O) :
    average (graphWeight x y J) H =
      average (graphWeight x y L) (fun z =>
        ratio S (graphWeight x y J) (graphWeight x y L) z * H z) := by
  simpa only [one_mul, mul_one] using
    ratio_local ha ht hs (continuous_const (y := (1 : ℝ))) (fun _ _ _ => rfl) hh hu

theorem ratio_sub (ha : Agree x y J L O T) (ht : T ⊆ S) (hs : Disjoint S O)
    (hf : Continuous F) (hr : Reads F S) (hh : Continuous H) (hu : Reads H O) :
    average (graphWeight x y J) (fun z => F z * H z) -
        average (graphWeight x y L) (fun z => F z * H z) =
      average (graphWeight x y L) (fun z =>
        (ratio S (graphWeight x y J) (graphWeight x y L) z - 1) * F z * H z) := by
  have hv := positive_graph x y L
  have hq := ratio_positive (positive_graph x y J) hv S
  rw [ratio_local ha ht hs hf hr hh hu, ← sub_average hv.cont
    ((hq.cont.fun_mul hf).fun_mul hh) (hf.fun_mul hh)]
  simp only [sub_mul, one_mul]

end Delete

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
