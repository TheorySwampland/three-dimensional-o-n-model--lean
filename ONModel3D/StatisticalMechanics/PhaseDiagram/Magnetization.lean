module

public import ONModel3D.Definition.Phase
public import ONModel3D.StatisticalMechanics.Averaging
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! The thermodynamic maximum is attained, bounded and upper semicontinuous.
The zero set contains the entire open subcritical interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem continuous_spin (N : ℕ+) (x : Site) :
    Continuous fun σ : SpinConfiguration N => (σ x).val :=
  continuous_subtypeVal.comp (continuous_apply x)

theorem integrable_spin (ν : ProbabilityMeasure (SpinConfiguration N)) (x : Site) :
    Integrable (fun σ => (σ x).val) ν.toMeasure :=
  (continuous_spin N x).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem magnetization_apply (ν : ProbabilityMeasure (SpinConfiguration N)) (i : Fin N) :
    magnetization ν i = ∫ σ, (σ 0).val i ∂ν.toMeasure :=
  eval_integral_piLp (integrable_spin ν 0).eval_piLp i

theorem continuous_magnetization (N : ℕ+) :
    Continuous (magnetization (N := N)) := by
  have hc : Continuous fun ν : ProbabilityMeasure (SpinConfiguration N) =>
      fun i : Fin N => magnetization ν i := by
    apply continuous_pi
    intro i
    simp only [magnetization_apply]
    exact ProbabilityMeasure.continuous_integral_continuousMap
      (⟨_, (PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) i).comp
        (continuous_spin N 0)⟩ : C(SpinConfiguration N, ℝ))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin N => ℝ)).comp hc

theorem norm_magnetization_le_one (ν : ProbabilityMeasure (SpinConfiguration N)) :
    ‖magnetization ν‖ ≤ 1 := by
  simpa only [magnetization, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
    (μ := ν.toMeasure) (f := fun σ => (σ 0).val) (C := 1)
    (Eventually.of_forall fun σ => by simp)

theorem isCompact_stationary_gibbs (N : ℕ+) (β : ℝ) :
    IsCompact {ν : ProbabilityMeasure (SpinConfiguration N) |
      IsTranslationInvariant ν ∧ IsGibbsState β ν} :=
  ((isClosed_translationInvariant N).inter (isClosed_gibbs N β)).isCompact

/-- The supremum in the statement is a maximum over a nonempty compact set. -/
theorem exists_maximizer (N : ℕ+) (β : ℝ) :
    ∃ ν : ProbabilityMeasure (SpinConfiguration N), IsTranslationInvariant ν ∧
      IsGibbsState β ν ∧ ‖magnetization ν‖ = spontaneousMagnetization N β := by
  obtain ⟨μ,hμ,gμ⟩ := exists_translationInvariant_gibbs N β
  obtain ⟨ν,hν,hmax⟩ := (isCompact_stationary_gibbs N β).exists_isMaxOn
    ⟨μ,hμ,gμ⟩ (continuous_magnetization N).norm.continuousOn
  refine ⟨ν,hν.1,hν.2,Eq.symm (IsGreatest.csSup_eq ?_)⟩
  refine ⟨⟨ν,hν.1,hν.2,rfl⟩, ?_⟩
  rintro m ⟨τ,hτ,gτ,rfl⟩
  exact hmax ⟨hτ,gτ⟩

theorem norm_magnetization_le (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) :
    ‖magnetization ν‖ ≤ spontaneousMagnetization N β := by
  unfold spontaneousMagnetization
  refine le_csSup ?_ ⟨ν,ht,hg,rfl⟩
  refine ⟨1, ?_⟩
  rintro m ⟨μ,_,_,rfl⟩
  exact norm_magnetization_le_one μ

/-- The range assertion in the phase diagram holds for all real parameters. -/
theorem spontaneousMagnetization_mem_Icc (N : ℕ+) (β : ℝ) :
    spontaneousMagnetization N β ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨ν,_,_,hν⟩ := exists_maximizer N β
  rw [← hν]
  exact ⟨norm_nonneg _, norm_magnetization_le_one ν⟩

theorem spontaneousMagnetization_pos_iff (N : ℕ+) (β : ℝ) :
    0 < spontaneousMagnetization N β ↔ ∃ ν : ProbabilityMeasure (SpinConfiguration N),
      IsTranslationInvariant ν ∧ IsGibbsState β ν ∧ magnetization ν ≠ 0 := by
  constructor
  · intro h
    obtain ⟨ν,ht,hg,he⟩ := exists_maximizer N β
    exact ⟨ν,ht,hg,norm_pos_iff.mp (h.trans_eq he.symm)⟩
  · rintro ⟨ν,ht,hg,hν⟩
    exact (norm_pos_iff.mpr hν).trans_le (norm_magnetization_le ht hg)

theorem criticalBeta_eq_sInf (N : ℕ+) :
    criticalBeta N = sInf {β : ℝ | 0 < β ∧ 0 < spontaneousMagnetization N β} := by
  simp only [spontaneousMagnetization_pos_iff]
  rfl

theorem criticalBeta_nonneg (N : ℕ+) : 0 ≤ criticalBeta N :=
  Real.sInf_nonneg fun _ h => h.1.le

theorem criticalBeta_le_of_pos (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β) :
    criticalBeta N ≤ β := by
  rw [criticalBeta_eq_sInf]
  exact csInf_le ⟨0, fun _ h => h.1.le⟩ ⟨hβ,hm⟩

theorem spontaneousMagnetization_zero_of_lt (hβ : 0 < β) (hlt : β < criticalBeta N) :
    spontaneousMagnetization N β = 0 :=
  le_antisymm (le_of_not_gt fun hp => hlt.not_ge (criticalBeta_le_of_pos hβ hp))
    (spontaneousMagnetization_mem_Icc N β).1

theorem isClosed_stationary_gibbs_graph (N : ℕ+) :
    IsClosed {p : ℝ × ProbabilityMeasure (SpinConfiguration N) |
      IsTranslationInvariant p.2 ∧ IsGibbsState p.1 p.2} :=
  ((isClosed_translationInvariant N).preimage continuous_snd).inter (isClosed_gibbs_graph N)

/-- Closed graph and compact fibers give upper semicontinuity without a phase
classification or any monotonicity assumption. -/
theorem upperSemicontinuous_spontaneousMagnetization (N : ℕ+) :
    UpperSemicontinuous (spontaneousMagnetization N) := by
  apply upperSemicontinuous_iff_isClosed_preimage.mpr
  intro c
  let K := {p : ℝ × ProbabilityMeasure (SpinConfiguration N) |
    IsTranslationInvariant p.2 ∧ IsGibbsState p.1 p.2} ∩
    {p | c ≤ ‖magnetization p.2‖}
  have hc : IsClosed K := (isClosed_stationary_gibbs_graph N).inter
    (isClosed_le continuous_const ((continuous_magnetization N).comp continuous_snd).norm)
  have he : spontaneousMagnetization N ⁻¹' Set.Ici c = Prod.fst '' K := by
    ext β
    constructor
    · intro h
      obtain ⟨ν,ht,hg,hm⟩ := exists_maximizer N β
      exact ⟨(β,ν), ⟨⟨ht,hg⟩,show c ≤ ‖magnetization ν‖ from hm.symm ▸
        (show c ≤ spontaneousMagnetization N β from h)⟩, rfl⟩
    · rintro ⟨⟨β,ν⟩,⟨⟨ht,hg⟩,hm⟩,rfl⟩
      exact hm.trans (norm_magnetization_le ht hg)
  rw [he]
  exact isClosedMap_fst_of_compactSpace K hc

theorem continuousAt_of_spontaneousMagnetization_zero
    (h : spontaneousMagnetization N β = 0) : ContinuousAt (spontaneousMagnetization N) β := by
  refine continuousAt_iff_lower_upperSemicontinuousAt.mpr ⟨?_,
    upperSemicontinuous_spontaneousMagnetization N β⟩
  intro c hc
  exact Eventually.of_forall fun t =>
    (hc.trans_eq h).trans_le (spontaneousMagnetization_mem_Icc N t).1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
