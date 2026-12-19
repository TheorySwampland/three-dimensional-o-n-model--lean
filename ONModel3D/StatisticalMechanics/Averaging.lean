module

public import ONModel3D.StatisticalMechanics.Translation

/-! Translation averaging on the compact space of spin laws. We first average
along one translation and then impose finitely many commuting translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ}

open scoped ENNReal

/-- Uniform average of the first `n + 1` laws. -/
def averageLaw (u : ℕ → ProbabilityMeasure (SpinConfiguration N)) (n : ℕ) :
    ProbabilityMeasure (SpinConfiguration N) :=
  ⟨((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n+1), (u i).toMeasure, by
    constructor
    rw [smul_apply, smul_eq_mul, sum_apply]
    simp only [measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)⟩

theorem integral_averageLaw (u : ℕ → ProbabilityMeasure (SpinConfiguration N)) (n : ℕ)
    {F : SpinConfiguration N → ℝ} (hf : Continuous F) :
    (∫ σ, F σ ∂(averageLaw u n).toMeasure) =
      (∑ i ∈ Finset.range (n+1), ∫ σ, F σ ∂(u i).toMeasure) / (↑(n + 1 : ℕ) : ℝ) := by
  change (∫ σ, F σ ∂(((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n+1), (u i).toMeasure)) = _
  rw [integral_smul_measure, integral_finsetSum_measure
    (fun _ _ => hf.integrable_of_hasCompactSupport (.of_compactSpace _)),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem gibbs_averageLaw {u : ℕ → ProbabilityMeasure (SpinConfiguration N)}
    (h : ∀ i, IsGibbsState β (u i)) (n : ℕ) : IsGibbsState β (averageLaw u n) := by
  rw [isGibbsState_iff]
  intro Λ S F
  rw [integral_averageLaw u n (observe F).continuous,
    integral_averageLaw u n (continuous_resample β Λ (observe F))]
  exact congrArg (fun x : ℝ => x / (↑(n + 1 : ℕ) : ℝ))
    (Finset.sum_congr rfl fun i _ => (isGibbsState_iff _ _).mp (h i) Λ S F)

theorem translate_averageLaw (a : Site) (u : ℕ → ProbabilityMeasure (SpinConfiguration N)) (n : ℕ) :
    translate a (averageLaw u n) = averageLaw (fun i => translate a (u i)) n := by
  apply ext_of_observe
  intro S F
  rw [integral_translate _ _ (observe F).continuous,
    integral_averageLaw (F := fun σ => observe F (shift a σ)) u n
      ((observe F).continuous.comp (continuous_shift a)),
    integral_averageLaw _ _ (observe F).continuous]
  simp only [integral_translate _ _ (observe F).continuous]

theorem integral_bound (ν : ProbabilityMeasure (SpinConfiguration N))
    (F : C(SpinConfiguration N, ℝ)) : ‖∫ σ, F σ ∂ν.toMeasure‖ ≤ ‖F‖ := by
  simpa using norm_integral_le_of_norm_le_const (μ := ν.toMeasure) (f := fun σ => F σ)
    (Eventually.of_forall F.norm_coe_le_norm)

private theorem tendsto_average_difference (a : Site) (ν : ProbabilityMeasure (SpinConfiguration N))
    (F : C(SpinConfiguration N, ℝ)) :
    let u := fun i : ℕ => translate (i • a) ν
    Tendsto (fun n => (∫ σ, F σ ∂(translate a (averageLaw u n)).toMeasure) -
      ∫ σ, F σ ∂(averageLaw u n).toMeasure) atTop (𝓝 0) := by
  intro u
  let f := fun i => ∫ σ, F σ ∂(u i).toMeasure
  have hs (i : ℕ) : translate a (u i) = u (i+1) := by
    simp only [u, translate_add, add_smul, one_smul]
  refine squeeze_zero_norm (a := fun n => (‖F‖ + ‖F‖) / (↑(n+1 : ℕ) : ℝ)) (fun n => ?_)
    ((tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1))
  rw [translate_averageLaw, integral_averageLaw _ _ F.continuous, integral_averageLaw _ _ F.continuous,
    ← sub_div, ← Finset.sum_sub_distrib]
  simp only [hs]
  change ‖(∑ i ∈ Finset.range (n+1), (f (i+1) - f i)) / (↑(n+1 : ℕ) : ℝ)‖ ≤ _
  rw [Finset.sum_range_sub, norm_div, Real.norm_natCast]
  exact div_le_div_of_nonneg_right
    ((norm_sub_le _ _).trans (add_le_add (integral_bound _ F) (integral_bound _ F))) (by positivity)

private theorem fixed_of_average_tendsto (a : Site) (ν : ProbabilityMeasure (SpinConfiguration N))
    {μ : ProbabilityMeasure (SpinConfiguration N)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (ht : Tendsto (fun n => averageLaw (fun i => translate (i • a) ν) (φ n)) atTop (𝓝 μ)) :
    translate a μ = μ := by
  apply ext_of_observe
  intro S F
  apply sub_eq_zero.mp
  have hu := ((continuous_translate a).tendsto _).comp ht
  exact tendsto_nhds_unique ((tendsto_iff_observe.mp hu S F).sub (tendsto_iff_observe.mp ht S F))
    ((tendsto_average_difference a ν (observe F)).comp hφ.tendsto_atTop)

/-- A nonempty closed family stable under translation and finite averages
contains a translation-invariant law. The family need not consist of Gibbs laws. -/
theorem exists_translationInvariant_of_closed
    (K : Set (ProbabilityMeasure (SpinConfiguration N)))
    (hne : K.Nonempty) (hc : IsClosed K) (ht : ∀ ν ∈ K, ∀ a, translate a ν ∈ K)
    (hav : ∀ u : ℕ → ProbabilityMeasure (SpinConfiguration N), (∀ i, u i ∈ K) →
      ∀ n, averageLaw u n ∈ K) :
    ∃ ν ∈ K, IsTranslationInvariant ν := by
  let fixed (S : Finset Site) := K ∩ {ν | ∀ a ∈ S, translate a ν = ν}
  have hclosed (S : Finset Site) : IsClosed (fixed S) := by
    apply hc.inter
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_eq (continuous_translate a) continuous_id
  have hnonempty (S : Finset Site) : (fixed S).Nonempty := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨ν,hν⟩ := hne
      exact ⟨ν,hν,by simp⟩
    | @insert a S _ ih =>
      obtain ⟨ν,hν,hfix⟩ := ih
      let u := fun i : ℕ => translate (i • a) ν
      have hu (n : ℕ) : averageLaw u n ∈ fixed S := by
        refine ⟨hav u (fun i => ht ν hν _) n, ?_⟩
        intro b hb
        rw [translate_averageLaw]
        have he (i : ℕ) : translate b (u i) = u i := by
          rw [show u i = translate (i • a) ν from rfl, translate_add, add_comm,
            ← translate_add, hfix b hb]
        simp only [he]
      obtain ⟨μ,φ,hφ,hμ⟩ := CompactSpace.tendsto_subseq (averageLaw u)
      have hm : μ ∈ fixed S := (hclosed S).mem_of_tendsto hμ
        (Eventually.of_forall fun n => hu (φ n))
      refine ⟨μ, hm.1, ?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact fixed_of_average_tendsto _ ν hφ hμ
      · exact hm.2 b hb
  have hd : Directed (· ⊇ ·) fixed := by
    intro S T
    refine ⟨S ∪ T, fun _ h => ⟨h.1, ?_⟩, fun _ h => ⟨h.1, ?_⟩⟩
    · exact fun b hb => h.2 b (Finset.mem_union_left _ hb)
    · exact fun b hb => h.2 b (Finset.mem_union_right _ hb)
  obtain ⟨ν,hν⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    fixed hd hnonempty (fun S => (hclosed S).isCompact) hclosed
  have hm := Set.mem_iInter.mp hν
  exact ⟨ν, (hm ∅).1, (translationInvariant_iff ν).mpr fun a =>
    (hm {a}).2 a (Finset.mem_singleton_self a)⟩

/-- Translation-invariant Gibbs states exist for every real inverse temperature. -/
theorem exists_translationInvariant_gibbs (N : ℕ+) (β : ℝ) :
    ∃ ν : ProbabilityMeasure (SpinConfiguration N), IsTranslationInvariant ν ∧ IsGibbsState β ν := by
  obtain ⟨ν,hg,ht⟩ := exists_translationInvariant_of_closed
    {ν : ProbabilityMeasure (SpinConfiguration N) | IsGibbsState β ν}
    (exists_gibbs N β) (isClosed_gibbs N β) (fun _ hν a => gibbs_translate hν a)
    (fun _ hu n => gibbs_averageLaw hu n)
  exact ⟨ν,ht,hg⟩

/-- A uniform lower bound for all translates of a continuous test survives
stationarization. In particular, a nonzero lower bound on a spin component
produces a translation-invariant magnetized Gibbs state. -/
theorem exists_translationInvariant_gibbs_of_lower_bound
    {ν : ProbabilityMeasure (SpinConfiguration N)} (hg : IsGibbsState β ν)
    (F : C(SpinConfiguration N, ℝ)) {m : ℝ}
    (hl : ∀ a, m ≤ ∫ σ, F σ ∂(translate a ν).toMeasure) :
    ∃ μ : ProbabilityMeasure (SpinConfiguration N), IsTranslationInvariant μ ∧
      IsGibbsState β μ ∧ m ≤ ∫ σ, F σ ∂μ.toMeasure := by
  let K := {μ : ProbabilityMeasure (SpinConfiguration N) | IsGibbsState β μ} ∩
    {μ | ∀ a, m ≤ ∫ σ, F σ ∂(translate a μ).toMeasure}
  have hc : IsClosed K := by
    apply (isClosed_gibbs N β).inter
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_le continuous_const
      ((ProbabilityMeasure.continuous_integral_continuousMap F).comp (continuous_translate a))
  have ht : ∀ μ ∈ K, ∀ a, translate a μ ∈ K := by
    intro μ hμ a
    refine ⟨gibbs_translate hμ.1 a, ?_⟩
    intro b
    rw [translate_add]
    exact hμ.2 _
  have hav : ∀ u : ℕ → ProbabilityMeasure (SpinConfiguration N), (∀ i, u i ∈ K) →
      ∀ n, averageLaw u n ∈ K := by
    intro u hu n
    refine ⟨gibbs_averageLaw (fun i => (hu i).1) n, ?_⟩
    intro a
    rw [translate_averageLaw, integral_averageLaw _ _ F.continuous, le_div_iff₀ (by positivity)]
    calc
      _ = ∑ _i ∈ Finset.range (n+1), m := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => (hu i).2 a
  obtain ⟨μ,hμ,hstat⟩ := exists_translationInvariant_of_closed K ⟨ν,hg,hl⟩ hc ht hav
  exact ⟨μ,hstat,hμ.1,by simpa only [translate_zero] using hμ.2 0⟩

end QFTModel.ONModel3D.StatisticalMechanics
end
