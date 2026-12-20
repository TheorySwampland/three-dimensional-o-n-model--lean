module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Uniform
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Contraction
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Positivity

/-! Strict contraction persists on a right neighborhood of the cutoff,
continuity/star.md, lines 30–42. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open scoped Topology

theorem exists_contraction {n : ℕ} (hn : 0 < n)
    (h : ∀ t, 0 < t → (n:ℝ)*gain n t < (n+2:ℝ)*gain (n+2) t) :
    ∃ b : ℝ, cutoff n < b ∧ ∀ β : ℝ, 0 < β → β ≤ b → 6*β*gain n (6*β^2) < 1 := by
  have hl {β : ℝ} (hb : 0 < β) (hc : β ≤ cutoff n) : 6*β*gain n (6*β^2) < 1 :=
    contraction hn hb hc (h _ (by positivity))
  have hp : 0 < cutoff n := lt_trans (by positivity) (sixth_lt_cutoff hn)
  have ht : ContinuousAt (fun β : ℝ => 6*β^2) (cutoff n) := by fun_prop
  have hc : ContinuousAt (fun β : ℝ => 6*β*gain n (6*β^2)) (cutoff n) :=
    (continuousAt_const.mul continuousAt_id).mul
      ((continuousAt_gain hn (show 0 ≤ 6 * cutoff n ^ 2 by positivity)).comp
        (f := fun β : ℝ => 6*β^2) ht)
  have hu : {β : ℝ | 6*β*gain n (6*β^2) < 1} ∈ 𝓝[>] (cutoff n) :=
    mem_nhdsWithin_of_mem_nhds (hc.preimage_mem_nhds (Iio_mem_nhds (hl hp le_rfl)))
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hu
  refine ⟨b, hb, fun β hβ hβb => ?_⟩
  rcases le_or_gt β (cutoff n) with hle | hgt
  · exact hl hβ hle
  · exact hsub ⟨hgt, hβb⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
