module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Path.Bound
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Posterior.Box

/-! The first moment of displacement is common to every ordered coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Path

open MeasureTheory LeeYang PhaseDiagram Finset
open Moderate.Coupling (tableSum tableSum_pos complement integral_complement)
open Moderate.Exchange (tableRatio tableGain one_le_tableRatio continuous_tableRatio)
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E] {d : V → ℝ} {u v : E → V} {J s : E → ℝ}
  {f g : (V → ℝ) → ℝ}

open Split Transport
variable {U W : (V → ℝ) → ℝ} {t a k L D : ℝ}

variable {π : Measure ((V → ℝ) × (V → ℝ))}

def massSum (w : V → ℝ) := ∑ i, w i

theorem sum_cont : Continuous (massSum (V := V)) := by unfold massSum; fun_prop

theorem gap_eq (d w : V → ℝ) : gap d w = massSum w - massSum (d-w) := by
  rw [gap,sum_sub_distrib]; rfl

theorem first (h : Box d) (hJ : ∀ e, 0 ≤ J e)
    (hπ : IsPlan (law d (plus u v J s d)) (law d (minus u v J s d)) π) :
    (∫ z, cost id z ∂π) = avg d (plus u v J s d) (gap d) := by
  have hp := plus_weight u v hJ s d
  have hq := minus_weight u v hJ s d
  have hf : Continuous (fun w => massSum (d-w)) :=
    sum_cont.comp (continuous_const.sub continuous_id)
  have he : cost (ι := V) id = fun z => massSum z.1 - massSum z.2 := by
    ext z
    simp [cost,massSum,sum_sub_distrib]
  rw [he,integral_sub (hπ.integrable_fst (hp.integrable h sum_cont.continuousOn))
    (hπ.integrable_snd (hq.integrable h sum_cont.continuousOn)),
    hπ.integral_fst sum_cont.aestronglyMeasurable,hπ.integral_snd sum_cont.aestronglyMeasurable]
  change avg d _ massSum - avg d (fun w => plus u v J s d (d-w)) massSum = _
  rw [hp.avg_flip h sum_cont,← hp.sub h sum_cont.continuousOn hf.continuousOn,funext (gap_eq d)]

theorem gap_nonneg (h : Box d) (hJ : ∀ e, 0 ≤ J e) (s : E → ℝ) :
    0 ≤ avg d (plus u v J s d) (gap d) := by
  have hp := plus_weight u v hJ s d
  have hq := minus_weight u v hJ s d
  have hm := avg_cross h hp hq (plus_cross u v hJ s d) sum_cont
    (fun _ _ hw => sum_le_sum (fun i _ => hw i))
  have hf : Continuous (fun w => massSum (d-w)) :=
    sum_cont.comp (continuous_const.sub continuous_id)
  rw [funext (gap_eq d),hp.sub h sum_cont.continuousOn hf.continuousOn,
    ← hp.avg_flip h sum_cont,sub_nonneg]
  exact hm

theorem ordered (h : Box d) (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (s : E → ℝ)
    {c : ℝ → ℝ} (hc : ConvexOn ℝ Set.univ c) :
    ∃ π, IsOptimal (law d (plus u v J s d)) (law d (minus u v J s d)) (cost c) π ∧
      ∀ᵐ z ∂π, z.2 ≤ z.1 := by
  have hp := plus_weight u v hJ s d
  have hq := minus_weight u v hJ s d
  have := hp.prob h
  have := hq.prob h
  exact exists_ordered (hp.hasDensity h) (hq.hasDensity h)
    (normalize_cross h hp hq (plus_cross u v hJ s d)) hc

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Path
end
