module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Ordered
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Exhaustion
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.High
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PeriodicMesh
public import ONModel3D.StatisticalMechanics.PhaseDiagram.ContinuousDiagram
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.UniqueMagnetization

/-! Pass the finite cut tests to the entire closure of the ordered set.
No connectedness of this set is assumed. The input is continuity/boundary.md,
lines 17–37, with continuity/cut.md (7)–(8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open Filter
open scoped Topology

open MeasureTheory
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

open Critical

theorem isotropic_bound (hN : 2 ≤ N.val) (hb : 0 < β) :
    Cut.Bound β (isotropicState N β) := by
  obtain ⟨i,j,hi⟩ := distinct_axes hN
  obtain ⟨ht,hg,ho⟩ := isotropicState_spec N β
  have hu := (uniqueIsotropic_of_two_le hN hb).tendsto_torus (l := atTop)
    (p := dyadicProjection) (tendsto_const_nhds (x := β)) eventually_injOn_dyadic
  exact Cut.bound_periodic hi hb.le ht hg (spinSymmetric_of_isotropic ho)
    (Eventually.of_forall fun _ => hb.le) hu (dyadicPairBound hi _ hb)

theorem equal_kernel (hN : 2 ≤ N.val) (hb : 0 < β)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) :
    spinTwoPoint μ = spinTwoPoint (isotropicState N β) := by
  rw [← (uniqueIsotropic_of_two_le hN hb).average_eq ht hg]
  exact (funext (XY.Current.spinTwoPoint_average μ)).symm

theorem closure_ratio (hN : 2 ≤ N.val) (h : β ∈ closure (ordered N)) (r : ℕ) :
    1 ≤ Cut.ratio β (isotropicState N β) r := by
  obtain ⟨i,j,hi⟩ := distinct_axes hN
  have hu := uniqueIsotropic_of_two_le hN (positive_of_mem_closure h)
  obtain ⟨b,hb,ht⟩ := mem_closure_iff_seq_limit.mp h
  choose u hm using fun k => Cut.ordered_state hi (dyadicPairBound hi) (hb k).1 (hb k).2
  have hv := hu.tendsto ht (u := u)
    (Eventually.of_forall fun k => ⟨(hm k).1,(hm k).2.1,(hm k).2.2.1⟩)
  have hc := ((Cut.continuous_ratio N r).tendsto _).comp (ht.prodMk_nhds hv)
  exact ge_of_tendsto hc (Eventually.of_forall fun k => (hm k).2.2.2 r)

theorem closure_not_summable (hN : 2 ≤ N.val) (h : β ∈ closure (ordered N)) :
    ¬ Summable (spinTwoPoint (isotropicState N β)) := by
  intro hs
  have hb := positive_of_mem_closure h
  obtain ⟨r,hr⟩ := Cut.strict_ratio_of_summable hb (isotropic_bound hN hb).nonneg hs
  exact hr.not_ge (closure_ratio hN h r)

theorem stationary_closure (hN : 2 ≤ N.val) (h : β ∈ closure (ordered N))
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) :
    ¬ Summable (spinTwoPoint μ) ∧ ∀ R : ℕ, (N:ℝ) / (12 * Real.exp 2 * β) * R ≤
      susceptibility μ R := by
  have hb := positive_of_mem_closure h
  have he := equal_kernel hN hb ht hg
  refine ⟨he.symm ▸ closure_not_summable hN h,fun R => ?_⟩
  rw [susceptibility, he]
  exact Cut.linear_lower hb (isotropic_bound hN hb).nonneg (closure_ratio hN h) R

theorem periodic_limit (hN : 2 ≤ N.val) (hb : 0 < β)
    {ι : Type*} {l : Filter ι} {t : ι → ℝ} {a : ι → Side}
    (ht : Tendsto t l (𝓝 β)) (ha : Tendsto (fun i => (a i).val) l atTop) :
    Tendsto (fun i => torusState N (t i) (project (a i))) l (𝓝 (isotropicState N β)) :=
  tendsto_periodic_of_two_le hN hb ht (eventually_injective ha)

theorem tendsto_chi_of_not_summable (hN : 2 ≤ N.val) (hb : 0 < β)
    (hs : ¬ Summable (spinTwoPoint (isotropicState N β)))
    {ι : Type*} {l : Filter ι} {t : ι → ℝ} {a : ι → Side}
    (ht : Tendsto t l (𝓝 β)) (ha : Tendsto (fun i => (a i).val) l atTop) :
    Tendsto (fun i => chi N (t i) (a i)) l atTop :=
  tendsto_chi hb ht ha (periodic_limit hN hb ht ha) (isotropic_bound hN hb).nonneg hs

theorem unbounded_of_not_summable (hN : 2 ≤ N.val) (hb : 0 < β)
    (hs : ¬ Summable (spinTwoPoint (isotropicState N β))) : β ∈ unbounded N := by
  obtain ⟨a,ha⟩ := exists_sides
  exact sequence_unbounded N hb (a := a)
    (tendsto_chi_of_not_summable hN hb hs tendsto_const_nhds ha)

theorem tendsto_chi_of_closure (hN : 2 ≤ N.val) (h : β ∈ closure (ordered N))
    {ι : Type*} {l : Filter ι} {t : ι → ℝ} {a : ι → Side}
    (ht : Tendsto t l (𝓝 β)) (ha : Tendsto (fun i => (a i).val) l atTop) :
    Tendsto (fun i => chi N (t i) (a i)) l atTop :=
  tendsto_chi_of_not_summable hN (positive_of_mem_closure h) (closure_not_summable hN h) ht ha

theorem closure_subset (hN : 2 ≤ N.val) : closure (ordered N) ⊆ unbounded N :=
  fun _ h => unbounded_of_not_summable hN (positive_of_mem_closure h) (closure_not_summable hN h)

theorem unbounded_nonempty (hN : 2 ≤ N.val) : (unbounded N).Nonempty :=
  ⟨_,closure_subset hN (critical_mem_frontier N).1⟩

theorem lower (hN : 2 ≤ N.val) : (N:ℝ) / (6 - (N:ℝ)/(N+2)) < betaStar N :=
  cutoff_lt_betaStar (unbounded_nonempty hN)

theorem betaStar_pos (hN : 2 ≤ N.val) : 0 < betaStar N :=
  (lt_trans (by positivity : (0:ℝ) < (N:ℝ)/6) (sixth_lt_cutoff N.property)).trans (lower hN)

theorem betaStar_le_critical (hN : 2 ≤ N.val) : betaStar N ≤ criticalBeta N :=
  betaStar_le (closure_subset hN (critical_mem_frontier N).1)

theorem frontier_phase (hN : 2 ≤ N.val) (h : β ∈ frontier (ordered N)) :
    spontaneousMagnetization N β = 0 ∧ IsPureGibbsState β (isotropicState N β) ∧
    ∀ ν : ProbabilityMeasure (SpinConfiguration N), IsTranslationInvariant ν →
      IsGibbsState β ν → ν = isotropicState N β := by
  have hb := positive_of_mem_closure h.1
  have hm := frontier_zero (continuousOn_of_two_le hN) hb h
  exact ⟨hm,(zeroPhase_all N β hb hm).2,fun _ => stationary_eq_isotropic_of_zero hb hm⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
