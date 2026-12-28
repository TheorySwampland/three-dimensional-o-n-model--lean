module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Mixture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Cross

/-! Restrict a positive mixture to one branch of the resampling law.
The charge used to identify the branch may see additional angles that
are subsequently discarded. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory
open Chamber (branch)
open scoped Topology

variable {Γ : Type*} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace Γ]
  [MeasurableSingletonClass Γ] {k : Γ} {H J : Set Site}
  {L q : Spin → Γ} {X : Reading}

private theorem measurable_diff (hl : Measurable L) (hq : Measurable q) :
    Measurable (fun z : Spin × Spin => L (paste H z) - q z.1) :=
  (measurable_of_countable (fun p : Γ × Γ => p.1 - p.2)).comp
    ((hl.comp (paste_measurable _)).prodMk (hq.comp measurable_fst))

theorem branch_le (J : Set Site) (k : Γ) (hl : Measurable L) (hq : Measurable q)
    (hx : Valid X) :
    (∫ σ, X σ ∂branch H J L k) ≤
      (∫ σ, {τ | q τ = k}.indicator X σ ∂replaced H J) +
      (jointDraw J).real {z | L (paste H z) - q (paste H z) ≠ L z.1} := by
  let E := {z : Spin × Spin | L (paste H z) - L z.1 = k}
  let B := {z : Spin × Spin | L (paste H z) - q (paste H z) ≠ L z.1}
  let T := {τ | q τ = k}.indicator X
  have he : MeasurableSet E := measurable_diff hl hl (measurableSet_singleton k)
  have hm := (measurable_of_countable (fun p : Γ × Γ => p.1 - p.2)).comp
    ((hl.prodMk hq).comp (paste_measurable H))
  have hb : MeasurableSet B := (measurableSet_eq_fun hm (hl.comp measurable_fst)).compl
  have ht : Valid T := hx.mask (hq (measurableSet_singleton k))
  have ha : Integrable (X ∘ paste H) (jointDraw J) :=
    (hx.int (replaced H J)).comp_measurable (paste_measurable _)
  have hc : Integrable (T ∘ paste H) (jointDraw J) :=
    (ht.int (replaced H J)).comp_measurable (paste_measurable _)
  have hd : Integrable (B.indicator fun _ => (1:ℝ)) (jointDraw J) :=
    (integrable_const _).indicator hb
  rw [branch,integral_map (paste_measurable H).aemeasurable hx.1.aestronglyMeasurable,
    ← integral_indicator he,replaced,
    integral_map (paste_measurable H).aemeasurable ht.1.aestronglyMeasurable,
    ← integral_indicator_one hb]
  refine le_trans ?_ (integral_add hc hd).le
  refine integral_mono (ha.indicator he) (hc.add hd) fun z => ?_
  change E.indicator (X ∘ paste H) z ≤ T (paste H z) + B.indicator (fun _ => (1:ℝ)) z
  by_cases hz : z ∈ E
  · rw [Set.indicator_of_mem hz,Function.comp_apply]
    by_cases hw : z ∈ B
    · rw [Set.indicator_of_mem hw]
      exact (hx.2 _).2.trans (le_add_of_nonneg_left (ht.2 _).1)
    have hd' : L (paste H z) - q (paste H z) = L z.1 := Classical.byContradiction hw
    have hr : q (paste H z) = k := by
      change L (paste H z) - L z.1 = k at hz
      rw [← hd',sub_sub_cancel] at hz
      exact hz
    rw [Set.indicator_of_notMem hw,add_zero]
    exact (Set.indicator_of_mem (show paste H z ∈ {τ | q τ = k} from hr) X).ge
  rw [Set.indicator_of_notMem hz]
  exact add_nonneg (ht.2 _).1 (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

variable {ι : Type*} {l : Filter ι} {s : ι → Set Site} {a : ι → Spin → Γ}
  {V : ι → Γ → ProbabilityMeasure Spin} {Y : ι → Reading}

omit [AddCommGroup Γ] in
/-- A mask at k kills all other terms of a countable mixture in
the limit. For the surviving term the unmasked reading suffices. -/
theorem masked_mix (p : ProbabilityMeasure Γ) (ha : ∀ i, Measurable (a i))
    (hs : ∀ g, g ≠ k → Sector l (fun i => (V i g).toMeasure) a g)
    (hy : ∀ i, Valid (Y i))
    (hh : Tendsto (fun i => ∫ σ, Y i σ ∂(V i k).toMeasure) l (𝓝 0)) :
    Tendsto (fun i => ∫ σ, {τ | a i τ = k}.indicator (Y i) σ ∂mix p (V i)) l (𝓝 0) := by
  have ht (i) : Valid ({τ | a i τ = k}.indicator (Y i)) :=
    (hy i).mask (ha i (measurableSet_singleton k))
  refine mix_limit p ht fun g => ?_
  by_cases he : g = k
  · subst g
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun i => integral_nonneg fun σ => ((ht i).2 σ).1) ?_
    refine fun i => integral_mono ((ht i).int _) ((hy i).int _) ?_
    intro σ
    change {τ | a i τ = k}.indicator (Y i) σ ≤ Y i σ
    by_cases hm : a i σ = k
    · exact (Set.indicator_of_mem hm _).le
    rw [Set.indicator_of_notMem (show σ ∉ {τ | a i τ = k} from hm)]
    exact ((hy i).2 σ).1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hs g he)
    (fun i => integral_nonneg fun σ => ((ht i).2 σ).1) ?_
  intro i
  refine miss_le (ha i (measurableSet_singleton g)).compl
    (fun σ => ((ht i).2 σ).2) ?_
  intro σ hσ
  exact Set.indicator_of_notMem (fun hx => he
    ((show a i σ = g from Classical.byContradiction hσ).symm.trans hx)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
