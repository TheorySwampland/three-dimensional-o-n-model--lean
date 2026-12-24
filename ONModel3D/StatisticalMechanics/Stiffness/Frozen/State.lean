module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Order
public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic.Linarith

/-! The infinite-volume law of the signs with positive exterior signs, for
arbitrary nonnegative bond strengths and site fields. The laws of the finite
regions converge along all finite regions, since increasing functions have
decreasing expectations, continuity/scalar-variance/projection.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical Topology
open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {Λ Ω : Finset Site} {J : LatticeBond → ℝ} {g : Site → ℝ} {τ κ : Site → Bool}
  {F : (Site → Bool) → ℝ}

/-- The configurations positive on a finite set. -/
def positiveOn (S : Finset Site) : Set (Site → Bool) := {ω | ∀ x ∈ S, ω x = true}

theorem isClopen_positiveOn (S : Finset Site) : IsClopen (positiveOn S) := by
  have h : positiveOn S = ⋂ x ∈ S, (fun ω : Site → Bool => ω x) ⁻¹' {true} := by
    ext ω
    simp [positiveOn]
  rw [h]
  exact isClopen_biInter_finset fun x _ => (isClopen_discrete _).preimage (continuous_apply x)

theorem generate_positiveOn :
    (inferInstance : MeasurableSpace (Site → Bool)) =
      MeasurableSpace.generateFrom (Set.range positiveOn) := by
  apply le_antisymm
  · refine iSup_le fun x => ?_
    rintro _ ⟨s, _, rfl⟩
    have ht : MeasurableSet[MeasurableSpace.generateFrom (Set.range positiveOn)]
        ((fun ω : Site → Bool => ω x) ⁻¹' {true}) :=
      MeasurableSpace.measurableSet_generateFrom ⟨{x}, by ext ω; simp [positiveOn]⟩
    have hs : (fun ω : Site → Bool => ω x) ⁻¹' s =
        (if true ∈ s then (fun ω : Site → Bool => ω x) ⁻¹' {true} else ∅) ∪
          (if false ∈ s then ((fun ω : Site → Bool => ω x) ⁻¹' {true})ᶜ else ∅) := by
      ext ω
      by_cases h₁ : true ∈ s <;> by_cases h₂ : false ∈ s <;> cases h : ω x <;>
        simp [h, h₁, h₂]
    rw [hs]
    let m := MeasurableSpace.generateFrom (Set.range positiveOn)
    refine @MeasurableSet.union _ m _ _ ?_ ?_ <;> split
    · exact ht
    · exact @MeasurableSet.empty _ m
    · exact @MeasurableSet.compl _ _ m ht
    · exact @MeasurableSet.empty _ m
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨S, rfl⟩
    exact (isClopen_positiveOn S).isClosed.measurableSet

theorem isPiSystem_positiveOn : IsPiSystem (Set.range positiveOn) := by
  rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩ _
  refine ⟨S ∪ T, ?_⟩
  ext ω
  simp only [positiveOn, Set.mem_ofPred_eq, Finset.mem_union, Set.mem_inter_iff, or_imp,
    forall_and]

/-- The indicator of positive signs on a finite set. -/
def positiveTest (S : Finset Site) : C(Site → Bool, ℝ) :=
  ⟨(positiveOn S).indicator 1, (isClopen_positiveOn S).continuous_indicator continuous_const⟩

theorem positiveTest_mono (S : Finset Site) : Monotone (positiveTest S) := by
  intro ω η h
  change (positiveOn S).indicator (fun _ => (1:ℝ)) ω ≤ (positiveOn S).indicator (fun _ => (1:ℝ)) η
  by_cases hω : ω ∈ positiveOn S
  · have hη : η ∈ positiveOn S := fun x hx => Bool.eq_true_of_true_le (hω x hx ▸ h x)
    rw [Set.indicator_of_mem hω, Set.indicator_of_mem hη]
  · rw [Set.indicator_of_notMem hω]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- Two laws of the signs agree if they agree on all increasing local events. -/
theorem law_ext {μ ν : ProbabilityMeasure (Site → Bool)}
    (h : ∀ S, (∫ ω, positiveTest S ω ∂μ.toMeasure) = ∫ ω, positiveTest S ω ∂ν.toMeasure) :
    μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite _ generate_positiveOn isPiSystem_positiveOn ?_ (by simp)
  rintro _ ⟨S, rfl⟩
  have hm := (isClopen_positiveOn S).isClosed.measurableSet
  have := h S
  change (∫ ω, (positiveOn S).indicator 1 ω ∂μ.toMeasure) =
    ∫ ω, (positiveOn S).indicator 1 ω ∂ν.toMeasure at this
  rw [integral_indicator_one hm, integral_indicator_one hm] at this
  exact (measureReal_eq_measureReal_iff).mp this

/-- The law of the signs with positive exterior signs. -/
def regionLaw (Λ : Finset Site) (J : LatticeBond → ℝ) (g : Site → ℝ) (τ : Site → Bool) :
    ProbabilityMeasure (Site → Bool) :=
  ⟨∑ b : ↥Λ → Bool, (chance Λ J g τ b).toNNReal • Measure.dirac (merge τ b), by
    constructor
    rw [sum_apply]
    simp only [smul_apply, measure_univ, ← Finset.sum_smul]
    rw [← Real.toNNReal_sum_of_nonneg (fun b _ => (chance_pos Λ J g τ b).le),
      sum_chance, Real.toNNReal_one, one_smul]⟩

theorem integral_test (μ : ProbabilityMeasure (Site → Bool)) (hF : Continuous F) :
    Integrable F μ.toMeasure := hF.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integral_regionLaw (Λ : Finset Site) (J : LatticeBond → ℝ) (g : Site → ℝ)
    (τ : Site → Bool) (hF : Continuous F) :
    (∫ ω, F ω ∂(regionLaw Λ J g τ).toMeasure) = sample Λ J g τ F := by
  change (∫ ω, F ω ∂(∑ b : ↥Λ → Bool, (chance Λ J g τ b).toNNReal •
    Measure.dirac (merge τ b))) = _
  rw [integral_finsetSum_measure (fun _ _ =>
    hF.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def,
    Real.coe_toNNReal _ (chance_pos _ _ _ _ _).le, smul_eq_mul, mul_comm]

private theorem bounded (F : C(Site → Bool, ℝ)) (Λ : Finset Site) (J : LatticeBond → ℝ)
    (g : Site → ℝ) : -‖F‖ ≤ plus Λ J g F :=
  (average_const (sum_chance Λ J g fun _ => true) (-‖F‖)).symm.trans_le
    (average_mono (fun b => (chance_pos _ _ _ _ b).le) fun b =>
      (abs_le.mp (F.norm_coe_le_norm (merge _ b))).1)

private theorem cluster_integral (hJ : ∀ e, 0 ≤ J e) {ν : ProbabilityMeasure (Site → Bool)}
    (h : MapClusterPt ν atTop fun Λ => regionLaw Λ J g fun _ => true)
    (F : C(Site → Bool, ℝ)) (hF : Monotone F) :
    (∫ ω, F ω ∂ν.toMeasure) = ⨅ Λ, plus Λ J g F := by
  have hb : BddBelow (Set.range fun Λ => plus Λ J g F) :=
    ⟨-‖F‖, by rintro _ ⟨Λ, rfl⟩; exact bounded F Λ J g⟩
  have ht := tendsto_atTop_ciInf (fun _ _ h => plus_antitone hJ g hF h) hb
  obtain ⟨U, hU, hc⟩ := mapClusterPt_iff_ultrafilter.mp h
  have he := ((ProbabilityMeasure.continuous_integral_continuousMap F).tendsto ν).comp hc
  simp only [Function.comp_def, integral_regionLaw _ _ _ _ F.continuous] at he
  exact tendsto_nhds_unique he (ht.mono_left hU)

/-- The infinite-volume law with positive exterior signs. -/
def state (J : LatticeBond → ℝ) (g : Site → ℝ) : ProbabilityMeasure (Site → Bool) :=
  letI : Nonempty (ProbabilityMeasure (Site → Bool)) := ⟨regionLaw ∅ J g fun _ => true⟩
  limUnder atTop fun Λ => regionLaw Λ J g fun _ => true

theorem tendsto_regionLaw (hJ : ∀ e, 0 ≤ J e) (g : Site → ℝ) :
    Tendsto (fun Λ => regionLaw Λ J g fun _ => true) atTop (𝓝 (state J g)) := by
  obtain ⟨ν, _, hν⟩ := isCompact_univ.exists_mapClusterPt
    (u := fun Λ => regionLaw Λ J g fun _ => true) (f := atTop) (by simp)
  apply tendsto_nhds_limUnder
  exact ⟨ν, tendsto_nhds_of_unique_mapClusterPt fun μ hμ => law_ext fun S =>
    (cluster_integral hJ hμ _ (positiveTest_mono S)).trans
      (cluster_integral hJ hν _ (positiveTest_mono S)).symm⟩

theorem tendsto_plus (hJ : ∀ e, 0 ≤ J e) (g : Site → ℝ) (hF : Continuous F) :
    Tendsto (fun Λ => plus Λ J g F) atTop (𝓝 (∫ ω, F ω ∂(state J g).toMeasure)) :=
  (((ProbabilityMeasure.continuous_integral_continuousMap (⟨F, hF⟩ : C(_, ℝ))).tendsto _).comp
    (tendsto_regionLaw hJ g)).congr fun Λ => integral_regionLaw Λ J g _ hF

theorem state_le_plus (hJ : ∀ e, 0 ≤ J e) (g : Site → ℝ) (hF : Continuous F)
    (hm : Monotone F) (Λ : Finset Site) :
    (∫ ω, F ω ∂(state J g).toMeasure) ≤ plus Λ J g F :=
  le_of_tendsto (tendsto_plus hJ g hF) ((eventually_ge_atTop Λ).mono fun _ h =>
    plus_antitone hJ g hm h)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
