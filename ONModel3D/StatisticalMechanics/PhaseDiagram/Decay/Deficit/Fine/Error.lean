module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Pair

/-! The error from cutting a close pair or smoothing one label is summed over
the choices of the pending shifts. There is no loss for the shifts already joined. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Choice

open MeasureTheory Finset Cumulant

variable {ι Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [DecidableEq ι] {W : Choice ι Ω μ} {H : Finset ι} {l : ℕ} {s : State ι}
  {D : Dress ι Ω Unit} {C : Finset (Option ι)} {f g : ι} {A B : ℝ}

/-- The error at weight `w`, including the number of choices. -/
def cost (W : Choice ι Ω μ) (H : Finset ι) (A : ℝ) (l : ℕ) (w : ℝ) : ℝ :=
  2 ^ #H * W.base.error (fun _ : Unit => 1) A l w

theorem cost_mono (hg : ∀ U, (W.view U).Good) (ha : 0 ≤ A) {u v : ℝ} (hu : u ≤ v) :
    W.cost H A l u ≤ W.cost H A l v :=
  mul_le_mul_of_nonneg_left (Tower.error_mono (j := l) (hg ∅) (fun _ : Unit => 1) ha hu)
    (by positivity)

theorem cost_nonneg (hg : ∀ U, (W.view U).Good) (ha : 0 ≤ A) (hb : 0 ≤ B) : 0 ≤ W.cost H A l B :=
  mul_nonneg (by positivity) (Tower.error_nonneg (j := l) (hg ∅) (fun _ : Unit => 1) ha hb)

variable [Fintype ι]

theorem tail_le (hg : ∀ U, (W.view U).Good) (ha : 0 ≤ A) (l : ℕ) (s : State ι) :
    (∑ _ : Unit, |(1:ℝ)|) * (12 * W.base.tail l * (W.base.unit ^ W.base.label *
      (A * W.base.weight s))) ≤ W.base.error (fun _ : Unit => 1) A l (W.base.weight s) := by
  have hw : 0 < W.base.weight s := Tower.weight_pos (hg ∅) s
  have hu : 1 ≤ W.base.unit := (hg ∅).unit_one
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Tower.drift_ge (hg ∅) l)
    (by positivity)) (by simp)

variable [IsProbabilityMeasure μ]

theorem Ready.last_le (V : W.Ready H A l 2 2 s D) (hg : ∀ U, (W.view U).Good)
    (ha : 0 ≤ A) (h : W.Pair H l s C f g) (hC : State.rest C f g = ∅) :
    |W.total H s D - W.total H (s.last l C) (W.base.lastDress l s D f g)| ≤
      W.cost H A l (W.base.weight s) := by
  rw [total, total, ← alt_sub]
  refine abs_alt_le fun U hU => ?_
  rw [h.pick_last hU]
  exact ((V.valid U hU).near_last (hg U) (h.close _ hU) hC (fun _ => 1)).trans (tail_le hg ha l s)

theorem Ready.more_le (V : W.Ready H A l 2 2 s D) (hg : ∀ U, (W.view U).Good)
    (ha : 0 ≤ A) (h : W.Pair H l s C f g) (hC : State.rest C f g ≠ ∅) :
    |W.total H s D - (W.total H (s.merge l C f) (W.base.mergeDress l s D f g) -
        ∑ T ∈ State.parts C f g, W.total H (s.split l C f g T) (W.base.splitDress l s D f g))| ≤
      W.cost H A l (W.base.weight s) := by
  simp only [total]
  rw [← alt_sum, ← alt_sub, ← alt_sub]
  refine abs_alt_le fun U hU => ?_
  simp only [h.pick_merge hU, h.pick_split hU]
  exact ((V.valid U hU).near_more (hg U) (h.close _ hU) hC (fun _ => 1)).trans (tail_le hg ha l s)

theorem Ready.renew_le (V : W.Ready H A l 2 0 s D) (hg : ∀ U, (W.view U).Good)
    (hl : 1 ≤ l) (hl' : l ≤ W.base.last) (hC : C ∈ s.blocks) (hf : some f ∈ C)
    (h : ∀ U ⊆ H, (W.frame U).free l C f) :
    |W.total H s D - W.total H (s.renew l f) (W.base.renewDress l D f)| ≤
      W.cost H A l (W.base.weight s) := by
  rw [total, total, ← alt_sub]
  exact abs_alt_le fun U hU =>
    (V.valid U hU).renew_value (hg U) hl hl' hC hf (h U hU) (fun _ => 1)

theorem Ready.end_le (V : W.Ready ∅ A l 0 0 s D) (hg : ∀ U, (W.view U).Good) :
    |W.total ∅ s D| ≤ W.base.unit ^ W.base.label * (A * W.base.weight s) := by
  rw [total_empty]
  have he := (V.valid ∅ (empty_subset _)).abs_value_le (hg ∅) (fun _ => 1)
  rw [pick_empty, Fintype.sum_unique, abs_one, one_mul] at he
  exact he

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Choice
end
