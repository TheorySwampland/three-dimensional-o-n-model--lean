module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Ergodic
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Empty
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Disintegrate
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Kernel
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Projection
public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Moment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.ErgodicBox

/-! An aligned phase satisfies the two inputs which only concern the signs. The
spatial averages of the height converge to its mean, because they are
conditional expectations of the averages of the spins, and the conditional
covariance of the signs is summable.  -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact

open Filter MeasureTheory
open Color
open Frozen (IsSelectedState)
open Mark (Axes)
open PhaseDiagram.Periodic (cube cube_nonempty)
open PhaseDiagram.Quenched (boxMean tendsto_boxMean_of_ergodicGibbs)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {e : Spin N}

/-- The direction of the mean of an aligned phase. -/
theorem exists_direction (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) :
    ∃ e : Spin N, magnetization ν = spontaneousMagnetization N β • e.val ∧
      IsSelectedState β e 0 ν ∧ 0 < ⟪e.val, E.p⟫_ℝ := by
  have h0 : magnetization ν ≠ 0 := fun h => by
    have := ha.positive
    rw [h, inner_zero_right] at this
    exact lt_irrefl _ this
  obtain ⟨e, he, hs⟩ := Frozen.exists_selected (Amplitude.ergodic_of_phase hβ hν) hν.length h0
  exact ⟨e, he, hs, hs.axis_pos (u := Local.axisP E) ha.positive⟩

theorem integral_law_height (β : ℝ) (u : Spin N) (σ : SpinConfiguration N) (x : Site) :
    ∫ ω, coordinate u.val (Frozen.paint u σ ω) x ∂(Frozen.law β 0 (amplitude u.val σ)).toMeasure =
      height β 0 (amplitude u.val σ) x := by
  simp only [coordinate_paint, tinted, integral_mul_const]
  exact mul_comm _ _

/-- The mean of the height is the component of the magnetization. -/
theorem integral_lift (hν : IsSelectedState β e 0 ν) (hβ : 0 < β) (hu : 0 ≤ ⟪e.val, E.p⟫_ℝ)
    (x : Site) : ∫ σ, lift β E x σ ∂ν.toMeasure = ⟪E.p, magnetization ν⟫_ℝ := by
  have h := integral_height hν hβ (u := Local.axisP E) hu x
  simp only [zero_mul] at h
  exact h

/-- Averages of the heights are conditional expectations of averages of spins. -/
theorem integral_lift_average_le (hν : IsSelectedState β e 0 ν) (hβ : 0 < β)
    (hu : 0 ≤ ⟪e.val, E.p⟫_ℝ) (K : Finset Site) (a : ℝ) (x : Site) :
    ∫ σ, |(∑ k ∈ K, (lift β E (x + k) σ - a)) / K.card| ∂ν.toMeasure ≤
      ∫ σ, |(∑ k ∈ K, (coordinate E.p σ k - a)) / K.card| ∂ν.toMeasure := by
  let G (y : Site) (σ : SpinConfiguration N) : ℝ :=
    (∑ k ∈ K, (coordinate E.p σ (y + k) - a)) / K.card
  have cG (y : Site) : Continuous (G y) :=
    (continuous_finsetSum _ fun k _ => (continuous_coordinate_at E.p _).sub continuous_const).div_const _
  have h1 : ∫ σ, |G x σ| ∂ν.toMeasure = ∫ σ, |G 0 σ| ∂ν.toMeasure := by
    have h := integral_map (μ := ν.toMeasure) (hν.stationary x).measurable.aemeasurable
      (cG 0).abs.aestronglyMeasurable
    rw [(hν.stationary x).map_eq] at h
    refine Eq.trans (integral_congr_ae (.of_forall fun σ => ?_)) h.symm
    change |(∑ k ∈ K, (⟪E.p, (σ (x + k)).val⟫_ℝ - a)) / K.card| =
      |(∑ k ∈ K, (⟪E.p, (σ (x + (0 + k))).val⟫_ℝ - a)) / K.card|
    simp only [zero_add]
  have h2 : ∫ σ, |(∑ k ∈ K, (coordinate E.p σ k - a)) / K.card| ∂ν.toMeasure =
      ∫ σ, |G 0 σ| ∂ν.toMeasure := by simp only [G, zero_add]
  rw [h2, ← h1, hν.integral_frozen hβ (Local.axisP E) hu (cG x).abs]
  simp only [zero_mul]
  let P (σ : SpinConfiguration N) := (Frozen.law β 0 (amplitude E.p σ)).toMeasure
  have hb : ∃ B, ∀ σ, |G x σ| ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (cG x).continuousOn
    exact ⟨B, fun σ => hB σ trivial⟩
  obtain ⟨B, hB⟩ := hb
  have hc (σ : SpinConfiguration N) :
      Continuous fun ω => G x (Frozen.paint (Local.axisP E) σ ω) :=
    (cG x).comp (Frozen.continuous_paint_right _ σ)
  have hi (σ : SpinConfiguration N) {F : (Site → Bool) → ℝ} (hF : Continuous F) :
      Integrable F (P σ) := hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have e1 (σ : SpinConfiguration N) : (∑ k ∈ K, (lift β E (x + k) σ - a)) / K.card =
      ∫ ω, G x (Frozen.paint (Local.axisP E) σ ω) ∂P σ := by
    have hk (k : Site) : Integrable (fun ω => coordinate E.p (Frozen.paint (Local.axisP E) σ ω) (x + k)) (P σ) :=
      hi σ ((continuous_coordinate_at E.p _).comp (Frozen.continuous_paint_right _ σ))
    have hk' (k : Site) : Integrable (fun ω => coordinate E.p
        (Frozen.paint (Local.axisP E) σ ω) (x + k) - a) (P σ) := (hk k).sub (integrable_const a)
    rw [integral_div, integral_finsetSum _ fun k _ => hk' k]
    refine congrArg (· / (K.card : ℝ)) (Finset.sum_congr rfl fun k _ => ?_)
    rw [integral_sub (hk k) (integrable_const a), integral_const, probReal_univ, one_smul]
    exact congrArg (· - a) (integral_law_height β (Local.axisP E) σ (x + k)).symm
  refine integral_mono_of_nonneg (.of_forall fun σ => abs_nonneg _) ?_ (.of_forall fun σ => ?_)
  · refine Integrable.of_bound (C := B) ?_ (.of_forall fun σ => ?_)
    · have h := StronglyMeasurable.integral_kernel (κ := Frozen.frozenKernel (Local.axisP E) hβ.le e 0)
        (cG x).abs.measurable.stronglyMeasurable
      refine h.aestronglyMeasurable.congr (.of_forall fun σ => ?_)
      refine (Frozen.integral_frozenLaw (Local.axisP E) β e 0 σ (cG x).abs).trans ?_
      simp only [zero_mul]
    · exact abs_integral_law_le fun ω => (abs_abs _).trans_le (hB _)
  · change |(∑ k ∈ K, (lift β E (x + k) σ - a)) / K.card| ≤ _
    rw [e1]
    exact abs_integral_le_integral_abs

/-- The spatial averages of the height converge to its mean. -/
theorem meanErgodic (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) :
    MeanErgodic ν.toMeasure fun x σ => lift β E x σ - ⟪E.p, magnetization ν⟫_ℝ := by
  obtain ⟨e, he, hs, hu⟩ := exists_direction hβ hν ha
  have h1 : |⟪E.p, magnetization ν⟫_ℝ| ≤ 1 := by
    rw [abs_of_pos ha.positive]
    exact Frozen.inner_magnetization_le ν (Local.axisP E)
  refine ⟨fun x => ((measurable_height_axis hβ.le E.norm_p x).sub_const _).aestronglyMeasurable,
    fun x σ => ?_, fun η hη => ?_⟩
  · have h2 := height_mem hβ.le E.norm_p σ x
    refine (abs_sub _ _).trans ?_
    have h3 : |lift β E x σ| ≤ 1 := by
      rw [lift, abs_of_nonneg h2.1]
      exact h2.2
    linarith
  · have hW : Continuous fun v : Spin N => ⟪E.p, v.val⟫_ℝ :=
      continuous_const.inner (𝕜 := ℝ) continuous_subtypeVal
    have hl := tendsto_boxMean_of_ergodicGibbs (Amplitude.ergodic_of_phase hβ hν) hW
    rw [← Frozen.inner_magnetization] at hl
    obtain ⟨n, hn⟩ := (hl.eventually_le_const hη).exists
    refine ⟨cube n, cube_nonempty n, fun x =>
      (integral_lift_average_le hs hβ hu.le (cube n) _ x).trans (le_trans (le_of_eq ?_) hn)⟩
    refine integral_congr_ae (.of_forall fun σ => ?_)
    have hc : ((cube n).card : ℝ) ≠ 0 := by exact_mod_cast (cube_nonempty n).card_pos.ne'
    change |(∑ k ∈ cube n, (⟪E.p, (σ k).val⟫_ℝ - _)) / _| =
      |((cube n).card : ℝ)⁻¹ * ∑ k ∈ cube n, ⟪E.p, (σ k).val⟫_ℝ - _|
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp

/-- The conditional covariance of the signs is summable in mean. -/
theorem shortRange (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) : ShortRange β E ν := by
  obtain ⟨e, he, hs, hu⟩ := exists_direction hβ hν ha
  obtain ⟨c, hc, h⟩ := Frozen.exists_covariance_decay N hβ ha.positive 0
  refine ⟨9 * ∑' z, Frozen.stretched c z, fun x F => ?_⟩
  have h1 (y : Site) : ∫ σ, |covariance β 0 (amplitude E.p σ) x y| ∂ν.toMeasure ≤
      9 * Frozen.stretched c (y - x) := by
    rw [Frozen.stretched_dist]
    refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun σ => ?_)))
      (h ν e (Local.axisP E) 0 hs le_rfl le_rfl x y)
    have e1 : covariance β 0 (amplitude E.p σ) x y = Frozen.frozenCovariance β e 0 (Local.axisP E) σ x y := by
      rw [Frozen.frozenCovariance, zero_mul]
      rfl
    change |covariance β 0 (amplitude E.p σ) x y| = _
    rw [e1, abs_of_nonneg (Frozen.frozenCovariance_mem hβ.le e 0 (Local.axisP E) σ x y).1]
  have hsum := (Frozen.summable_stretched hc).comp_injective (sub_left_injective (b := x))
  refine (Finset.sum_le_sum fun y _ => h1 y).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((hsum.sum_le_tsum F fun y _ => Frozen.stretched_nonneg _ _).trans_eq ?_)
    (by norm_num)
  exact (Equiv.subRight x).tsum_eq (Frozen.stretched c)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact
end
