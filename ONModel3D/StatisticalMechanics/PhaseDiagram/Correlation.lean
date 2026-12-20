module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Mixing
public import MaximalCorrelation.Bound

/-! The absolute two-block bound gives a displacement independent of the
state for every fixed pair of cylinder tests. It therefore preserves ergodicity
in local limits of stationary mixing reflection-positive states. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation
  (IsLocalL2 IsReflectionPositiveState maximal_correlation_bound_explicit)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {S T : Finset Site} {r s : ℕ}

theorem exists_support_radius (S : Finset Site) :
    ∃ r : ℕ, (S : Set Site) ⊆ Metric.closedBall (0 : Site) r := by
  obtain ⟨c,hc⟩ := S.finite_toSet.isBounded.subset_closedBall (0 : Site)
  obtain ⟨r,hr⟩ := exists_nat_ge c
  exact ⟨r,hc.trans (Metric.closedBall_subset_closedBall hr)⟩

theorem local_shift_observe (ν : ProbabilityMeasure (SpinConfiguration N))
    (F : C(Pattern N S,ℝ)) (a : Site)
    (hr : (S : Set Site) ⊆ Metric.closedBall (0 : Site) r) :
    IsLocalL2 ν.toMeasure (Metric.closedBall a r) (fun σ => observe F (shift a σ)) := by
  have hc : Continuous fun σ => observe F (shift a σ) :=
    (observe F).continuous.comp (continuous_shift a)
  refine ⟨hc.measurable,hc.memLp_of_hasCompactSupport (.of_compactSpace _),?_⟩
  intro σ τ he
  apply congrArg F
  funext i
  apply he (a+i.val)
  have h := Metric.mem_closedBall.mp (hr i.property)
  rw [Metric.mem_closedBall, show dist (a+i.val) a = dist i.val 0 by
    simpa only [add_zero] using dist_add_left a i.val 0]
  exact h

theorem variance_le_norm_sq (ν : ProbabilityMeasure (SpinConfiguration N))
    (H : SpinConfiguration N → ℝ) (hc : Continuous H) {c : ℝ} (hb : ∀ σ, ‖H σ‖ ≤ c) :
    variance H ν.toMeasure ≤ c^2 := by
  refine (variance_le_expectation_sq hc.aestronglyMeasurable).trans ?_
  have hi : Integrable (H ^ 2) ν.toMeasure :=
    (hc.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_mono hi (integrable_const (c^2)) ?_).trans ?_
  · intro σ
    change (H σ)^2 ≤ c^2
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb σ) 2
  · simp

/-- The large-distance estimate for the actual operators on the spin product.
The constant comes from the general lattice theorem. -/
theorem cylinder_correlation_bound (hp : IsReflectionPositiveState ν.toMeasure)
    (F : C(Pattern N S,ℝ)) (G : C(Pattern N T,ℝ)) (a : Site)
    (hr : (S : Set Site) ⊆ Metric.closedBall (0 : Site) r)
    (hs : (T : Set Site) ⊆ Metric.closedBall (0 : Site) s)
    (hd : 4 * (1 + max (r : ℝ) (s : ℝ)) ≤ dist 0 a) :
    |lagCovariance ν (observe F) (observe G) a| ≤
      (300 * Real.sqrt ((1+(r:ℝ)) * (1+(s:ℝ))) / dist 0 a) * (‖F‖ * ‖G‖) := by
  let X := fun σ => observe F σ
  let Y := fun σ => observe G (shift a σ)
  have hX : IsLocalL2 ν.toMeasure (Metric.closedBall (0 : Site) r) X := by
    have he : shift (N := N) 0 = id := by funext σ x; simp [shift]
    simpa only [he,id_eq] using local_shift_observe ν F 0 hr
  have hY : IsLocalL2 ν.toMeasure (Metric.closedBall a s) Y :=
    local_shift_observe ν G a hs
  have hb := maximal_correlation_bound_explicit (Spin N) ν.toMeasure hp 0 a r s hd X Y hX hY
  rw [covariance_eq_sub hX.memLp hY.memLp] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hx : variance X ν.toMeasure ≤ ‖F‖^2 := variance_le_norm_sq ν X (observe F).continuous
    (fun _ => F.norm_coe_le_norm _)
  have hy : variance Y ν.toMeasure ≤ ‖G‖^2 :=
    variance_le_norm_sq ν Y ((observe G).continuous.comp (continuous_shift a))
      (fun _ => G.norm_coe_le_norm _)
  refine (Real.sqrt_le_sqrt (mul_le_mul hx hy (variance_nonneg _ _) (sq_nonneg _))).trans ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Uniform in the law. Choose the displacement before taking a weak limit. -/
theorem exists_uniform_shift (F : C(Pattern N S,ℝ)) (G : C(Pattern N T,ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Site, ∀ ν : ProbabilityMeasure (SpinConfiguration N), IsReflectionPositiveState ν.toMeasure →
      |lagCovariance ν (observe F) (observe G) a| ≤ ε := by
  obtain ⟨r,hr⟩ := exists_support_radius S
  obtain ⟨s,hs⟩ := exists_support_radius T
  let C := 300 * Real.sqrt ((1+(r:ℝ)) * (1+(s:ℝ)))
  obtain ⟨n,hn⟩ := exists_nat_gt (max (4*(1 + max (r:ℝ) (s:ℝ))) (C * (‖F‖ * ‖G‖) / ε))
  let a : Site := fun _ => n
  have ha : (n : ℝ) ≤ dist 0 a := by
    rw [dist_zero_left, ← Int.norm_natCast]
    exact norm_le_pi_norm a 0
  have hd := (max_lt_iff.mp hn).1.le.trans ha
  have hd0 : 0 < dist 0 a := lt_of_lt_of_le (by positivity) hd
  refine ⟨a, fun ν hp => (cylinder_correlation_bound hp F G a hr hs hd).trans ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hd0, mul_comm ε]
  exact (div_le_iff₀ hε).mp ((max_lt_iff.mp hn).2.le.trans ha)

theorem smallCovariance_of_mem_closure
    (hν : ν ∈ closure {μ : ProbabilityMeasure (SpinConfiguration N) |
      IsReflectionPositiveState μ.toMeasure}) : HasSmallCovariance ν := by
  intro S T F G ε hε
  obtain ⟨a,ha⟩ := exists_uniform_shift F G hε
  refine ⟨a,?_⟩
  exact closure_minimal (fun μ hμ => ha μ hμ)
    (isClosed_le (continuous_lagCovariance (observe F) (observe G) a).abs continuous_const) hν

theorem closed_ergodic_of_reflectionPositive
    (hp : ∀ β : ℝ, 0 < β → ∀ ν : ProbabilityMeasure (SpinConfiguration N),
      IsErgodicGibbsState β ν → IsReflectionPositiveState ν.toMeasure) :
    IsClosed {p : ↥(Set.Ioi (0 : ℝ)) × ProbabilityMeasure (SpinConfiguration N) |
      IsErgodicGibbsState p.1.val p.2} := by
  let E := {p : ↥(Set.Ioi (0 : ℝ)) × ProbabilityMeasure (SpinConfiguration N) |
    IsErgodicGibbsState p.1.val p.2}
  have hmap : Set.MapsTo Prod.snd E
      {μ : ProbabilityMeasure (SpinConfiguration N) | IsReflectionPositiveState μ.toMeasure} :=
    fun p he => hp _ p.1.property _ he
  have hk : IsClosed {p : ↥(Set.Ioi (0 : ℝ)) × ProbabilityMeasure (SpinConfiguration N) |
      IsTranslationInvariant p.2 ∧ IsGibbsState p.1.val p.2} :=
    (isClosed_stationary_gibbs_graph N).preimage
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
  apply isClosed_of_closure_subset
  intro p h
  have hg := closure_minimal (s := E)
    (t := {p : ↥(Set.Ioi (0 : ℝ)) × ProbabilityMeasure (SpinConfiguration N) |
      IsTranslationInvariant p.2 ∧ IsGibbsState p.1.val p.2})
    (fun _ he => ⟨he.2.1,he.1⟩) hk h
  exact ergodic_of_smallCovariance hg.1 hg.2
    (smallCovariance_of_mem_closure (hmap.closure continuous_snd h))

theorem continuousOn_of_reflectionPositive
    (hl : ∀ β : ℝ, 0 < β → ∀ ν : ProbabilityMeasure (SpinConfiguration N),
      IsErgodicGibbsState β ν → ‖magnetization ν‖ = spontaneousMagnetization N β)
    (hp : ∀ β : ℝ, 0 < β → ∀ ν : ProbabilityMeasure (SpinConfiguration N),
      IsErgodicGibbsState β ν → IsReflectionPositiveState ν.toMeasure) :
    ContinuousOn (spontaneousMagnetization N) (Set.Ioi 0) :=
  continuousOn_of_closed_ergodic hl (closed_ergodic_of_reflectionPositive hp)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
