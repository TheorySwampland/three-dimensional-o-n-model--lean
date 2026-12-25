module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.GaussianShift
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! Every represented field limit of a translation invariant lattice state is
translation invariant, as needed for the one-step flat limits of
large-charge/exponent.md. The lattice identity is passed to the limit on compact
windows and extended to all tests by continuity of the represented moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat

open Filter MeasureTheory QFTInfra.Foundation
open Critical (RealTest MomentFamily RepresentsMoments componentTest projectTest
  HasPositiveSpinMoments)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {μ : FieldLaw N}
  {M : MomentFamily N} {n : ℕ} {R : ℕ → Scale} {s : ℕ → ℝ}

theorem component_moment_shift_of_compact (hp : HasPositiveSpinMoments ν)
    (ht : IsTranslationInvariant ν) (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun k => ν.map (fun σ => s k • fluctuation 0 (R k) σ)) μ)
    (l : Fin n → Fin N) (f : Fin n → RealTest) (hf : ∀ i, HasCompactSupport (⇑(f i)))
    (u : Point 2) :
    mixedMoment μ (fun i => spatialShift u (componentTest (l i) (f i))) =
      mixedMoment μ (fun i => componentTest (l i) (f i)) := by
  obtain ⟨a,ha⟩ := exists_tendsto_samplePoint hR u
  let y (k : ℕ) : Point 2 := samplePoint (R k) (a k)
  let F (i : Fin n) : SpinTest N := componentTest (l i) (f i)
  let S (w : Point 2) (i : Fin n) : RealTest := (f i).compSubConstCLM ℝ (-w)
  let q := SchwartzMap.seminorm ℝ 0 0 (E := Point 2) (F := SpinSpace N)
  have hq : Continuous q :=
    (schwartz_withSeminorms ℝ (Point 2) (SpinSpace N)).continuous_seminorm (0,0)
  let ε (k : ℕ) : ℝ := ∑ i, q (spatialShift (y k) (F i) - spatialShift u (F i))
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ =>
      (hq.tendsto _).comp ((((continuous_spatialShift (F i)).tendsto u).comp ha).sub_const
        (spatialShift u (F i)))
    simp only [sub_self,map_zero,Finset.sum_const_zero] at h
    exact h
  obtain ⟨B,hB⟩ := (Metric.isBounded_range_of_tendsto y ha).exists_norm_le
  have hy (k : ℕ) : ‖y k‖ ≤ B := hB _ (Set.mem_range_self k)
  have hu : ‖u‖ ≤ B := le_of_tendsto' ha.norm hy
  obtain ⟨K,hK⟩ := (isCompact_iUnion hf).isBounded.exists_norm_le
  obtain ⟨χ,hχ,hχ0,hχ1⟩ := exists_dominating_window (K + B)
  have hS {w : Point 2} (hw : ‖w‖ ≤ B) (i : Fin n) {x : Point 2} (hx : S w i x ≠ 0) :
      χ x = 1 := by
    have h : ‖x + w‖ ≤ K := by
      refine hK _ (Set.mem_iUnion.mpr ⟨i,subset_tsupport _ ?_⟩)
      simpa only [S,SchwartzMap.compSubConstCLM_apply,sub_neg_eq_add,Function.mem_support] using hx
    refine hχ1 x ?_
    calc ‖x‖ = ‖x + w - w‖ := by rw [add_sub_cancel_right]
      _ ≤ K + B := (norm_sub_le _ _).trans (add_le_add h hw)
  have hd (k : ℕ) (i : Fin n) (x : Point 2) : |(S (y k) i - S u i) x| ≤ ε k * χ x := by
    by_cases h : S (y k) i x = 0 ∧ S u i x = 0
    · rw [sub_apply,h.1,h.2,sub_zero,abs_zero]
      exact mul_nonneg (Finset.sum_nonneg fun i _ => apply_nonneg _ _) (hχ0 x)
    have h1 : χ x = 1 := by
      by_cases h0 : S (y k) i x = 0
      · exact hS hu i fun h' => h ⟨h0,h'⟩
      · exact hS (hy k) i h0
    rw [h1,mul_one]
    refine (abs_le_component (l i) _ x).trans ?_
    rw [component_sub,← spatialShift_component,← spatialShift_component]
    exact Finset.single_le_sum (f := fun i => q (spatialShift (y k) (F i) - spatialShift u (F i)))
      (fun i _ => apply_nonneg _ _) (Finset.mem_univ i)
  have hg (i : Fin n) (x : Point 2) : |S u i x| ≤ (∑ i, q (F i)) * χ x := by
    by_cases h : S u i x = 0
    · rw [h,abs_zero]
      exact mul_nonneg (Finset.sum_nonneg fun i _ => apply_nonneg _ _) (hχ0 x)
    rw [hS hu i h,mul_one]
    refine (abs_le_component (l i) (f i) (x - -u)).trans ?_
    exact Finset.single_le_sum (f := fun i => q (F i)) (fun i _ => apply_nonneg _ _)
      (Finset.mem_univ i)
  let ρ (k : ℕ) := ν.map (fun σ => s k • fluctuation 0 (R k) σ)
  have hm : Tendsto (fun k => mixedMoment (ρ k) (fun i => spatialShift (y k) (F i))) atTop
      (𝓝 (mixedMoment μ (fun i => spatialShift u (F i)))) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Finset (Fin n)))
      (f := fun t k => mixedMoment (ρ k) (t.piecewise
        (fun i => componentTest (l i) (S (y k) i - S u i)) (fun i => componentTest (l i) (S u i))))
      (a := fun t => if t = ∅ then mixedMoment μ (fun i => spatialShift u (F i)) else 0)
      (x := atTop) fun t _ => by
        by_cases h0 : t = ∅
        · subst t
          simpa only [Finset.piecewise_empty,ite_eq_left,F,spatialShift_component] using
            (hl.2 n (fun i => componentTest (l i) (S u i))).2.2
        · simpa only [ite_eq_right h0] using tendsto_piecewise_zero hp hl l hχ
            (fun k i => S (y k) i - S u i) (S u) hε _ hd hg (Finset.ne_empty_iff_nonempty.mp h0)
    rw [Finset.sum_ite_eq' Finset.univ ∅,ite_eq_left (Finset.mem_univ _)] at h
    refine h.congr fun k => ?_
    rw [← mixedMoment_add_univ (hl.2 n · |>.2.1 k)]
    simp only [component_sub,sub_add_cancel,F,spatialShift_component,S]
    rfl
  refine tendsto_nhds_unique_of_eventuallyEq hm (hl.2 n F).2.2 (.of_forall fun k => ?_)
  simp only [ρ,mixedMoment_smul_fluctuation]
  rw [mixedMoment_shift_sample ht]

/-- Translation invariance of all moments on arbitrary vector tests. -/
theorem mixedMoment_shift_scaled (hp : HasPositiveSpinMoments ν)
    (ht : IsTranslationInvariant ν) (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun k => ν.map (fun σ => s k • fluctuation 0 (R k) σ)) μ)
    (hm : RepresentsMoments μ M) (u : Point 2) (f : Fin n → SpinTest N) :
    mixedMoment μ (fun i => spatialShift u (f i)) = mixedMoment μ f := by
  have hc (l : Fin n → Fin N) : (fun g : Fin n → RealTest =>
      mixedMoment μ (fun i => componentTest (l i) ((g i).compSubConstCLM ℝ (-u)))) =
      fun g => mixedMoment μ (fun i => componentTest (l i) (g i)) := by
    refine Continuous.ext_on (dense_pi Set.univ fun i _ => SchwartzMap.dense_hasCompactSupport)
      ((continuous_component_moment hm l).comp (continuous_pi fun i =>
        (SchwartzMap.compSubConstCLM ℝ (-u)).continuous.comp (continuous_apply i)))
      (continuous_component_moment hm l) fun g hg => ?_
    simpa only [spatialShift_component] using
      component_moment_shift_of_compact hp ht hR hl l g (fun i => hg i (Set.mem_univ i)) u
  rw [mixedMoment_component (fun l f => (hm n l f).1),
    mixedMoment_component (fun l f => (hm n l f).1) f]
  exact Finset.sum_congr rfl fun l _ => congrFun (hc l) fun i => projectTest (l i) (f i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat
end
