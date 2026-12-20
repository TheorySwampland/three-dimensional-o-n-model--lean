module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.BlockLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Classification

/-! Equality of the lengths of the stationary ergodic magnetizations at a
single positive inverse temperature implies continuity at that temperature.
The laws used nearby need only satisfy the periodic block upper bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open StatMech.FrontierA

open Periodic (blockMoment cube)

variable {N : ℕ+} {β : ℝ}

private def blockSublevel (N : ℕ+) (C c : ℝ) :
    Set (ℝ × ProbabilityMeasure (SpinConfiguration N)) :=
  {p | IsTranslationInvariant p.2 ∧ IsGibbsState p.1 p.2} ∩
    ⋂ r : ℕ, {p | p.1 * (blockMoment (cube r) p.2 - c^2) ≤
      (N : ℝ) * C * (isingDyadicSide r : ℝ)⁻¹}

private theorem isClosed_blockSublevel (N : ℕ+) (C c : ℝ) :
    IsClosed (blockSublevel N C c) := by
  refine (isClosed_stationary_gibbs_graph N).inter (isClosed_iInter fun r => ?_)
  exact isClosed_le (continuous_fst.mul
    (((Periodic.continuous_blockMoment N (cube r)).comp continuous_snd).sub continuous_const))
    continuous_const

private theorem mem_blockSublevel_of_upper {c C : ℝ}
    (hβ : 0 < β) (hc : spontaneousMagnetization N β ≤ c)
    {ν : ProbabilityMeasure (SpinConfiguration N)}
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hu : ∀ r, blockMoment (cube r) ν ≤ spontaneousMagnetization N β ^ 2 +
      (N : ℝ) * (C / isingDyadicSide r / β)) :
    (β,ν) ∈ blockSublevel N C c := by
  refine ⟨⟨ht,hg⟩,Set.mem_iInter.mpr fun r => ?_⟩
  have h := (hu r).trans (add_le_add_left
    (pow_le_pow_left₀ (spontaneousMagnetization_mem_Icc N β).1 hc 2) _)
  have hb := (sub_le_iff_le_add'.mpr h)
  refine (mul_le_mul_of_nonneg_left hb hβ.le).trans_eq ?_
  rw [mul_left_comm β, mul_div_cancel₀ _ hβ.ne',div_eq_mul_inv,mul_assoc]

private theorem le_of_mem_blockSublevel {c C : ℝ} (hβ : 0 < β) (hc : 0 ≤ c)
    (hl : ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsErgodicGibbsState β μ →
      ‖magnetization μ‖ = spontaneousMagnetization N β)
    {ν : ProbabilityMeasure (SpinConfiguration N)} (h : (β,ν) ∈ blockSublevel N C c) :
    spontaneousMagnetization N β ≤ c := by
  have ht := Periodic.tendsto_inv_side.const_mul ((N : ℝ) * C)
  rw [mul_zero] at ht
  have he : β * (spontaneousMagnetization N β ^ 2 - c^2) ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards with r
    have hl' := Periodic.blockMoment_lower_of_length hl h.1.1 h.1.2 _ (Periodic.cube_nonempty r)
    exact (mul_le_mul_of_nonneg_left (sub_le_sub hl' (le_refl (c^2))) hβ.le).trans
      (Set.mem_iInter.mp h.2 r)
  exact le_of_sq_le_sq (sub_nonpos.mp (nonpos_of_mul_nonpos_right he hβ)) hc

theorem continuousAt_of_maximal_length (hβ : 0 < β)
    (hl : ∀ ν : ProbabilityMeasure (SpinConfiguration N), IsErgodicGibbsState β ν →
      ‖magnetization ν‖ = spontaneousMagnetization N β) :
    ContinuousAt (spontaneousMagnetization N) β := by
  refine continuousAt_iff_lower_upperSemicontinuousAt.mpr
    ⟨lowerSemicontinuousAt_iff.mpr ?_,upperSemicontinuous_spontaneousMagnetization N β⟩
  intro c hc
  rcases lt_or_ge c 0 with hn | hn
  · exact Eventually.of_forall fun b => hn.trans_le (spontaneousMagnetization_mem_Icc N b).1
  obtain ⟨C,_,hu⟩ := Periodic.exists_stationary_block_upper
  have hk := isClosedMap_fst_of_compactSpace _ (isClosed_blockSublevel N C c)
  have hnot : β ∉ Prod.fst '' blockSublevel N C c := by
    rintro ⟨⟨b,μ⟩,hm,he⟩
    change b = β at he
    subst b
    exact hc.not_ge (le_of_mem_blockSublevel hβ hn hl hm)
  filter_upwards [hk.isOpen_compl.mem_nhds hnot,lt_mem_nhds hβ] with b hb hp
  apply lt_of_not_ge
  intro he
  obtain ⟨μ,ht,hg,hm⟩ := hu N b hp
  exact hb ⟨(b,μ),mem_blockSublevel_of_upper hp he ht hg hm,rfl⟩

theorem continuousOn_of_maximal_length
    (hl : ∀ β : ℝ, 0 < β → ∀ ν : ProbabilityMeasure (SpinConfiguration N),
      IsErgodicGibbsState β ν → ‖magnetization ν‖ = spontaneousMagnetization N β) :
    ContinuousOn (spontaneousMagnetization N) (Set.Ioi 0) :=
  fun b hb => (continuousAt_of_maximal_length hb (hl b hb)).continuousWithinAt

theorem continuousAt_of_classification (hβ : 0 < β)
    (h : ∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
      ClassifiesPhases β phase) : ContinuousAt (spontaneousMagnetization N) β :=
  continuousAt_of_maximal_length hβ ((classification_iff N β).mp h).1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
