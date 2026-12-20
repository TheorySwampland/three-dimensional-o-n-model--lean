module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Finite
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Boundary
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Select

/-! Identify the divergence set by local periodic convergence and
finite cut contraction, including its infimum. See continuity/endpoint.md,
lines 7–26 and 38–60, and os/vector/fixed.md, lines 44–54. -/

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

theorem tendsto_chi_of_summable (hN : 2 ≤ N.val) (hb : 0 < β)
    (hs : Summable (spinTwoPoint (isotropicState N β)))
    {ι : Type*} {l : Filter ι} {t : ι → ℝ} {a : ι → Side}
    (ht : Tendsto t l (𝓝 β)) (ha : Tendsto (fun i => (a i).val) l atTop) :
    Tendsto (fun i => chi N (t i) (a i)) l
      (𝓝 (∑' x, spinTwoPoint (isotropicState N β) x)) := by
  obtain ⟨_,_,h⟩ := distinct_axes hN
  exact periodic_summable_limit h hb ht ha (periodic_limit hN hb ht ha)
    (isotropic_bound hN hb).nonneg hs

theorem not_summable_of_closure (hN : 2 ≤ N.val) (h : β ∈ closure (unbounded N)) :
    0 < β ∧ ¬ Summable (spinTwoPoint (isotropicState N β)) := by
  have hl : unbounded N ⊆ Set.Ici (betaStar N) := fun _ hb => betaStar_le hb
  have hb := (betaStar_pos hN).trans_le (closure_minimal hl isClosed_Ici h)
  refine ⟨hb,fun hs => ?_⟩
  obtain ⟨b,a,ht,ha,hχ⟩ := unbounded_sequence h
  exact not_tendsto_atTop_of_tendsto_nhds (tendsto_chi_of_summable hN hb hs ht ha) hχ

theorem unbounded_iff (hN : 2 ≤ N.val) :
    β ∈ unbounded N ↔ 0 < β ∧ ¬ Summable (spinTwoPoint (isotropicState N β)) :=
  ⟨fun h => not_summable_of_closure hN (subset_closure h),
    fun h => unbounded_of_not_summable hN h.1 h.2⟩

theorem unbounded_iff_stationary (hN : 2 ≤ N.val) (hb : 0 < β)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) :
    β ∈ unbounded N ↔ ¬ Summable (spinTwoPoint μ) := by
  rw [equal_kernel hN hb ht hg,unbounded_iff hN]
  exact and_iff_right hb

theorem unbounded_closed (hN : 2 ≤ N.val) : IsClosed (unbounded N) :=
  isClosed_of_closure_subset (fun _ h => (unbounded_iff hN).mpr (not_summable_of_closure hN h))

theorem betaStar_mem (hN : 2 ≤ N.val) : betaStar N ∈ unbounded N :=
  (unbounded_closed hN).csInf_mem (unbounded_nonempty hN) (unbounded_bddBelow N)

theorem betaStar_isLeast (hN : 2 ≤ N.val) : IsLeast (unbounded N) (betaStar N) :=
  ⟨betaStar_mem hN,fun _ h => betaStar_le h⟩

theorem summable_of_lt (hN : 2 ≤ N.val) (hb : 0 < β) (hl : β < betaStar N) :
    Summable (spinTwoPoint (isotropicState N β)) :=
  of_not_not fun hs => hl.not_ge (betaStar_le (unbounded_of_not_summable hN hb hs))

theorem not_summable_star (hN : 2 ≤ N.val) :
    ¬ Summable (spinTwoPoint (isotropicState N (betaStar N))) :=
  ((unbounded_iff hN).mp (betaStar_mem hN)).2

theorem tendsto_chi_star (hN : 2 ≤ N.val)
    {ι : Type*} {l : Filter ι} {t : ι → ℝ} {a : ι → Side}
    (ht : Tendsto t l (𝓝 (betaStar N))) (ha : Tendsto (fun i => (a i).val) l atTop) :
    Tendsto (fun i => chi N (t i) (a i)) l atTop :=
  tendsto_chi_of_not_summable hN (betaStar_pos hN) (not_summable_star hN) ht ha

theorem tendsto_chi_of_lt (hN : 2 ≤ N.val) (hb : 0 < β) (hl : β < betaStar N)
    {ι : Type*} {l : Filter ι} {t : ι → ℝ} {a : ι → Side}
    (ht : Tendsto t l (𝓝 β)) (ha : Tendsto (fun i => (a i).val) l atTop) :
    Tendsto (fun i => chi N (t i) (a i)) l
      (𝓝 (∑' x, spinTwoPoint (isotropicState N β) x)) :=
  tendsto_chi_of_summable hN hb (summable_of_lt hN hb hl) ht ha

theorem tendsto_susceptibility_left (hN : 2 ≤ N.val) :
    Tendsto (fun b => ∑' x, spinTwoPoint (isotropicState N b) x) (𝓝[<] (betaStar N)) atTop := by
  have hp := betaStar_pos hN
  have hu := (uniqueIsotropic_of_two_le hN hp).continuousAt
  have ht := hu.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (betaStar N)))
  refine tendsto_atTop.mpr fun C => ?_
  obtain ⟨r,hr⟩ := ((local_unbounded (isotropic_bound hN hp).nonneg
    (not_summable_star hN)).eventually_gt_atTop C).exists
  have h := ((continuous_local N r).tendsto _).comp ht
  filter_upwards [h.eventually_const_lt hr,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp)] with b hC hlt hpos
  exact hC.le.trans ((summable_of_lt hN hpos hlt).sum_le_tsum (box r)
    (fun x _ => (isotropic_bound hN hpos).nonneg x))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
