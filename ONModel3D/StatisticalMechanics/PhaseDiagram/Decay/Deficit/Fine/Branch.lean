module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Layer

/-! The choices of offsets are kept together in each branch, so the branch
count is the same as in the merging without differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Choice

open MeasureTheory Finset Cumulant

variable {ι Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [DecidableEq ι] [Fintype ι] {W : Choice ι Ω μ} {H : Finset ι} {l : ℕ}
  {s : State ι} {D : Dress ι Ω Unit} {C : Finset (Option ι)} {f g : ι} {A X E : ℝ}

theorem absorb {m : ℕ} (hm : 1 ≤ m) (he : 0 ≤ E) {x y : ℝ}
    (h : |x - y| ≤ E) (hy : |y| ≤ m * X) : |x| ≤ m * (X + E) := by
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h2 := le_mul_of_one_le_left he h1
  rw [mul_add]
  linarith [abs_sub_abs_le_abs_sub x y]

/-- If the subsequent nodes are bounded by `X` per branch, allow the error
of one cut at the current node. -/
theorem Ready.branch_test (V : W.Ready H A l 2 2 s D) (hg : ∀ U, (W.view U).Good)
    {Z : Ω → ℝ} (hZ : W.Probes Z)
    (ha : 0 ≤ A) (hl : l ≤ W.base.last) (h : W.Pair H l s C f g)
    (c : Close W.base.frame l s C f g) (he : W.cost H A l (W.base.weight s) ≤ E) (hx : 0 ≤ X)
    (next : ∀ s' D', Step W.base.frame l s s' → order s' < order s → W.Ready H A l 2 2 s' D' →
      |W.assess Z H s' D'| ≤ branch s' * X) :
    |W.assess Z H s D| ≤ branch s * (X + E) := by
  have he' : 0 ≤ E := (cost_nonneg hg ha (Tower.weight_pos (hg ∅) s).le).trans he
  by_cases hr : State.rest C f g = ∅
  · refine absorb (branch_pos s) he' ((V.last_test hg hZ ha h hr).trans he) ?_
    refine (next _ _ (.last c hr) (order_last c) (V.last hg hl h hr)).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast branch_last c hr) hx
  refine absorb (branch_pos s) he' ((V.more_test hg hZ ha h hr).trans he) ?_
  have hm := next _ _ (.merge c hr) (order_merge V.family c).le (V.merge hg hl h hr)
  have hs (T) (ht : T ∈ State.parts C f g) :=
    next _ _ (.split c ht) (order_split V.family c ht).le (V.split hg hl h ht)
  refine (abs_sub _ _).trans ((add_le_add hm ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hs))).trans ?_)
  rw [← sum_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast branch_sum V.family c hr) hx

theorem Ready.branch_le (V : W.Ready H A l 2 2 s D) (hg : ∀ U, (W.view U).Good)
    (ha : 0 ≤ A) (hl : l ≤ W.base.last) (h : W.Pair H l s C f g)
    (c : Close W.base.frame l s C f g) (he : W.cost H A l (W.base.weight s) ≤ E) (hx : 0 ≤ X)
    (next : ∀ s' D', Step W.base.frame l s s' → order s' < order s → W.Ready H A l 2 2 s' D' →
      |W.total H s' D'| ≤ branch s' * X) :
    |W.total H s D| ≤ branch s * (X + E) :=
  V.branch_test hg (own hg) ha hl h c he hx next

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Choice
end
