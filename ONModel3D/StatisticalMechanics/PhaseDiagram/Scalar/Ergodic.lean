module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.ErgodicLine
import Mathlib.Tactic.Linarith

/-! Joint mixing and the invariant-event zero-one law, scalar-phase/README.md §2.4.
Pair the two digits at each edge to approximate events by one finite window.
Independence is used only to multiply the two one-colour limits. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter MeasureTheory
open scoped Topology symmDiff

private abbrev Tape (S : Finset LatticeBond) := ↥S → Digit × Digit

private def sample (S : Finset LatticeBond) (ω : Net) : Tape S :=
  fun i => (ω.1 i.val,ω.2 i.val)

private theorem measurable_sample (S : Finset LatticeBond) : Measurable (sample S) :=
  Measurable.of_eval fun i => ((measurable_pi_apply i.val).comp measurable_fst).prodMk
    ((measurable_pi_apply i.val).comp measurable_snd)

private theorem sample_singleton (S : Finset LatticeBond) (a : Tape S) :
    sample S ⁻¹' {a} = cylinder S (Prod.fst ∘ a) ×ˢ cylinder S (Prod.snd ∘ a) := by
  ext ω
  change sample S ω = a ↔ (∀ i : ↥S, ω.1 i.val = (a i).1) ∧ (∀ i : ↥S, ω.2 i.val = (a i).2)
  exact ⟨fun h => ⟨fun i => congrArg Prod.fst (congrFun h i),
    fun i => congrArg Prod.snd (congrFun h i)⟩,fun h => funext fun i => Prod.ext (h.1 i) (h.2 i)⟩

private theorem exists_net_window (ρ : Measure Net) [IsFiniteMeasure ρ]
    {A : Set Net} (hA : MeasurableSet A) {ε : ℝ} (he : 0 < ε) :
    ∃ (S : Finset LatticeBond) (u : Finset (Tape S)), ρ.real ((sample S ⁻¹' ↑u) ∆ A) < ε := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow Digit Digit LatticeBond
  obtain ⟨S,u,h⟩ := exists_finite_window (ρ.map e.symm) (e.measurable hA) he
  rw [map_measureReal_apply e.symm.measurable
    ((S.measurable_restrict u.measurableSet).symmDiff (e.measurable hA)),
    Set.preimage_symmDiff,e.symm_preimage_preimage] at h
  exact ⟨S,u,h⟩

private theorem measure_window_inter (ρ : Measure Net) [IsFiniteMeasure ρ]
    {E : Type} [MeasurableSpace E] [MeasurableSingletonClass E] (u : Finset E)
    {f : Net → E} (hf : Measurable f) (B : Set Net) :
    ρ.real ((f ⁻¹' ↑u) ∩ B) = ∑ a ∈ u, ρ.real ((f ⁻¹' {a}) ∩ B) := by
  rw [← measureReal_restrict_apply (hf u.measurableSet),
    ← sum_measureReal_preimage_singleton u (fun a _ => hf (measurableSet_singleton a))]
  exact Finset.sum_congr rfl fun a _ => measureReal_restrict_apply (hf (measurableSet_singleton a))

variable {μ ν : Measure Line} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
private theorem sample_mixing (hμ : LineMixing μ) (hν : LineMixing ν)
    (S : Finset LatticeBond) (a : Tape S) (T : Finset LatticeBond) (b : Tape T) :
    Tendsto (fun z => (μ.prod ν).real (sample S ⁻¹' {a} ∩ shiftNet z ⁻¹' (sample T ⁻¹' {b})))
      cofinite (𝓝 ((μ.prod ν).real (sample S ⁻¹' {a}) * (μ.prod ν).real (sample T ⁻¹' {b}))) := by
  have h := (hμ S (Prod.fst ∘ a) T (Prod.fst ∘ b)).mul
    (hν S (Prod.snd ∘ a) T (Prod.snd ∘ b))
  rw [mul_mul_mul_comm] at h
  have eq (z : Site) : shiftNet z = Prod.map (shiftLine z) (shiftLine z) := rfl
  simp only [sample_singleton,eq,Set.preimage_prod_map_prod,Set.prod_inter_prod,
    measureReal_prod_prod]
  exact h

private theorem window_mixing (hμ : LineMixing μ) (hν : LineMixing ν)
    (S : Finset LatticeBond) (u : Finset (Tape S)) (T : Finset LatticeBond) (v : Finset (Tape T)) :
    Tendsto (fun z => (μ.prod ν).real (sample S ⁻¹' ↑u ∩ shiftNet z ⁻¹' (sample T ⁻¹' ↑v)))
      cofinite (𝓝 ((μ.prod ν).real (sample S ⁻¹' ↑u) * (μ.prod ν).real (sample T ⁻¹' ↑v))) := by
  have hs := measurable_sample S
  have ht := measurable_sample T
  rw [← sum_measureReal_preimage_singleton u (fun a _ => hs (measurableSet_singleton a)),
    ← sum_measureReal_preimage_singleton v (fun b _ => ht (measurableSet_singleton b)),
    Finset.sum_mul]
  simp_rw [measure_window_inter _ u hs,Finset.mul_sum]
  refine tendsto_finsetSum u fun a _ => ?_
  refine (tendsto_finsetSum v fun b _ => sample_mixing hμ hν S a T b).congr' ?_
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [Set.inter_comm _ (shiftNet z ⁻¹' (sample T ⁻¹' ↑v)),← Set.preimage_comp,
    measure_window_inter _ v (ht.comp (measurable_shiftNet z))]
  exact Finset.sum_congr rfl fun b _ => congrArg (μ.prod ν).real (Set.inter_comm _ _)

private theorem change (ρ : Measure Net) [IsProbabilityMeasure ρ] {A U B : Set Net}
    (ha : MeasurableSet A) (hu : MeasurableSet U) (hb : MeasurableSet B) :
    |ρ.real (U ∩ B) - ρ.real (A ∩ B)| ≤ ρ.real (U ∆ A) ∧
      |ρ.real U * ρ.real B - ρ.real A * ρ.real B| ≤ ρ.real (U ∆ A) := by
  constructor
  · refine (abs_measureReal_sub_le_measureReal_symmDiff (hu.inter hb).nullMeasurableSet
      (ha.inter hb).nullMeasurableSet).trans ?_
    rw [← Set.inter_symmDiff_distrib_right]
    exact measureReal_mono Set.inter_subset_left
  · rw [← sub_mul,abs_mul,abs_of_nonneg measureReal_nonneg]
    exact (mul_le_of_le_one_right (abs_nonneg _) measureReal_le_one).trans
      (abs_measureReal_sub_le_measureReal_symmDiff hu.nullMeasurableSet ha.nullMeasurableSet)

theorem net_mixing (sμ : ∀ z, MeasurePreserving (shiftLine z) μ μ)
    (sν : ∀ z, MeasurePreserving (shiftLine z) ν ν) (hμ : LineMixing μ) (hν : LineMixing ν)
    {A B : Set Net} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    Tendsto (fun z => (μ.prod ν).real (A ∩ shiftNet z ⁻¹' B)) cofinite
      (𝓝 ((μ.prod ν).real A * (μ.prod ν).real B)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hq : 0 < ε/5 := by positivity
  obtain ⟨S,u,hu⟩ := exists_net_window (μ.prod ν) ha hq
  obtain ⟨T,v,hv⟩ := exists_net_window (μ.prod ν) hb hq
  have hm := measurable_sample S u.measurableSet
  have hn := measurable_sample T v.measurableSet
  filter_upwards [Metric.tendsto_nhds.mp (window_mixing hμ hν S u T v) _ hq] with z hz
  have hf := shiftNet_preserving (sμ z) (sν z)
  have h₁ := (change (μ.prod ν) ha hm (hf.measurable hb)).1
  have h₂ := (change (μ.prod ν) ha hm hb).2
  have h₃ := (change (μ.prod ν) (hf.measurable hb) (hf.measurable hn) hm).1
  have h₄ := (change (μ.prod ν) hb hn hm).2
  rw [Set.inter_comm _ (sample S ⁻¹' ↑u), Set.inter_comm _ (sample S ⁻¹' ↑u),
    ← Set.preimage_symmDiff,hf.measureReal_preimage (hn.symmDiff hb).nullMeasurableSet] at h₃
  rw [mul_comm _ ((μ.prod ν).real (sample S ⁻¹' ↑u)),
    mul_comm _ ((μ.prod ν).real (sample S ⁻¹' ↑u))] at h₄
  rw [Real.dist_eq,abs_lt] at hz ⊢
  rw [abs_le] at h₁ h₂ h₃ h₄
  constructor <;> linarith only [hu,hv,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,hz.1,hz.2]

theorem net_zero_one (sμ : ∀ z, MeasurePreserving (shiftLine z) μ μ)
    (sν : ∀ z, MeasurePreserving (shiftLine z) ν ν) (hμ : LineMixing μ) (hν : LineMixing ν)
    {A : Set Net} (ha : MeasurableSet A) (hi : ∀ z, shiftNet z ⁻¹' A = A) :
    (μ.prod ν) A = 0 ∨ (μ.prod ν) A = 1 := by
  have h := net_mixing sμ sν hμ hν ha ha
  simp only [hi,Set.inter_self] at h
  have he : (μ.prod ν).real A * (μ.prod ν).real A = (μ.prod ν).real A :=
    tendsto_nhds_unique h tendsto_const_nhds
  have hp : (μ.prod ν).real A * (1 - (μ.prod ν).real A) = 0 := by
    rw [mul_sub,mul_one,he,sub_self]
  rcases mul_eq_zero.mp hp with hl | hr
  · exact Or.inl ((measureReal_eq_zero_iff).mp hl)
  · right
    rw [← measure_univ (μ := μ.prod ν),← measureReal_eq_measureReal_iff,probReal_univ]
    exact (sub_eq_zero.mp hr).symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
