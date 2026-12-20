module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Box
import ONModel3D.StatisticalMechanics.PhaseDiagram.Reading
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The mean ergodic limit on the positive dyadic cubes of
continuity/quenched.md, line 80. Apply the invariant approximation
theorem to tests whose cube averages agree asymptotically with those
of the original reading. The boundary estimate ensures shift stability. -/

noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open Filter MeasureTheory StatMech.FrontierA
open Periodic (cube cube_nonempty)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {W : Spin N → ℝ}

private theorem eventually_mem_cube {x : Site} (hx : ∀ i, 0 ≤ x i) :
    ∀ᶠ a : ℕ in atTop, x ∈ cube a := by
  simp only [Periodic.cube, Fintype.mem_piFinset, Finset.mem_Ico]
  apply eventually_all.mpr
  intro i
  filter_upwards [eventually_ge_atTop (x i).toNat] with a ha
  refine ⟨hx i, ?_⟩
  rw [isingDyadicSide_eq]
  have h := Nat.lt_two_pow_self (n := a+2)
  omega

private theorem eventually_close_shift (hW : Continuous W) (z : Site)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : ℕ in atTop, ∀ σ, |boxMean a W (shift z σ) - boxMean a W σ| ≤ ε := by
  let q : Site := fun i => max (-z i) 0
  have hq : ∀ i, 0 ≤ q i := fun i => le_max_right _ _
  have hp : ∀ i, 0 ≤ (q + z) i := fun i => neg_le_iff_add_nonneg.mp (le_max_left _ _)
  obtain ⟨r, hr, hr'⟩ := ((eventually_mem_cube hq).and (eventually_mem_cube hp)).exists
  let V : C(Spin N,ℝ) := ⟨W,hW⟩
  have hv (s : Spin N) : |W s| ≤ ‖V‖ := V.norm_coe_le_norm s
  have ht : Tendsto (fun a => 6 * ‖V‖ * ((isingDyadicSide r : ℝ) / isingDyadicSide a))
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (Periodic.tendsto_inv_side.const_mul (isingDyadicSide r : ℝ)).const_mul (6 * ‖V‖)
  filter_upwards [eventually_ge_atTop r, ht.eventually_le_const (half_pos hε)] with a ha he σ
  let τ := shift (-q) σ
  have h1 : shift (q + z) τ = shift z σ := by
    funext x
    simp [τ, shift, ← add_assoc]
  have h2 : shift q τ = σ := by
    funext x
    simp [τ, shift]
  have hu := (abs_boxMean_shift_le ha hr' hv τ).trans he
  have hw := (abs_boxMean_shift_le ha hr hv τ).trans he
  rw [h1] at hu
  rw [h2, abs_sub_comm] at hw
  exact (abs_sub_le _ _ _).trans ((add_le_add hu hw).trans_eq (add_halves ε))

private def average (a : ℕ) (G : C(SpinConfiguration N,ℝ)) (σ : SpinConfiguration N) : ℝ :=
  ((cube a).card : ℝ)⁻¹ * ∑ x ∈ cube a, G (shift x σ)

private def sameAverage (W : Spin N → ℝ) : Set C(SpinConfiguration N,ℝ) :=
  {G | ∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℕ in atTop, ∀ σ, |average a G σ - boxMean a W σ| ≤ ε}

private theorem convex_sameAverage (W : Spin N → ℝ) : Convex ℝ (sameAverage W) := by
  intro G hG H hH u v hu hv huv ε hε
  filter_upwards [hG ε hε, hH ε hε] with a hg hh σ
  have he : average a (u • G + v • H) σ - boxMean a W σ =
      u * (average a G σ - boxMean a W σ) + v * (average a H σ - boxMean a W σ) := by
    simp only [average, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination boxMean a W σ * huv
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hg σ) hu)
    (mul_le_mul_of_nonneg_left (hh σ) hv)).trans_eq (by rw [← add_mul, huv, one_mul])

private theorem shift_sameAverage (hW : Continuous W) (z : Site) {G : C(SpinConfiguration N,ℝ)}
    (hG : G ∈ sameAverage W) : G.comp ⟨_,continuous_shift z⟩ ∈ sameAverage W := by
  intro ε hε
  filter_upwards [hG (ε/2) (half_pos hε), eventually_close_shift hW z (half_pos hε)]
    with a ha hz σ
  have he : average a (G.comp ⟨_,continuous_shift z⟩) σ = average a G (shift z σ) := by
    unfold average
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun x _ => ?_)
    change G (shift z (shift x σ)) = G (shift x (shift z σ))
    apply congrArg G
    funext y
    simp only [shift, add_left_comm x z]
  rw [he]
  exact (abs_sub_le _ _ _).trans
    ((add_le_add (ha (shift z σ)) (hz σ)).trans_eq (add_halves ε))

private theorem continuous_average (a : ℕ) (G : C(SpinConfiguration N,ℝ)) :
    Continuous (average a G) :=
  continuous_const.mul (continuous_finsetSum _ fun x _ => G.continuous.comp (continuous_shift x))

private theorem integral_average_le (ht : IsTranslationInvariant ν)
    (a : ℕ) (G : C(SpinConfiguration N,ℝ)) (c : ℝ) :
    (∫ σ, |average a G σ - c| ∂ν.toMeasure) ≤ ∫ σ, |G σ - c| ∂ν.toMeasure := by
  let H : C(SpinConfiguration N,ℝ) :=
    ⟨fun σ => |G σ - c|, (G.continuous.sub continuous_const).abs⟩
  have hn : ((cube a).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (cube_nonempty a).card_pos.ne'
  have hh (x : Site) : (∫ σ, H (shift x σ) ∂ν.toMeasure) = ∫ σ, H σ ∂ν.toMeasure := by
    rw [← integral_translate x ν H.continuous, (translationInvariant_iff ν).mp ht x]
  have he : (∫ σ, average a H σ ∂ν.toMeasure) = ∫ σ, H σ ∂ν.toMeasure := by
    unfold average
    rw [integral_const_mul, integral_finsetSum]
    · simp only [hh, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn]
    · exact fun x _ => (H.continuous.comp (continuous_shift x)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  refine le_trans ?_ he.le
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((continuous_average a H).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
  filter_upwards with σ
  have heq : average a G σ - c =
      ((cube a).card : ℝ)⁻¹ * ∑ x ∈ cube a, (G (shift x σ) - c) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn]
    rfl
  rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((cube a).card : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

private theorem eventually_integral_le (ht : IsTranslationInvariant ν)
    {G : C(SpinConfiguration N,ℝ)} (hG : G ∈ sameAverage W) (c : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : ℕ in atTop, (∫ σ, |boxMean a W σ - c| ∂ν.toMeasure) ≤
      ε + ∫ σ, |G σ - c| ∂ν.toMeasure := by
  filter_upwards [hG ε hε] with a ha
  have hi : Integrable (fun σ => |average a G σ - c|) ν.toMeasure :=
    ((continuous_average a G).sub continuous_const).abs.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  calc
    _ ≤ ∫ σ, ε + |average a G σ - c| ∂ν.toMeasure := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        ((integrable_const ε).add hi) (ae_of_all _ fun σ => ?_)
      refine (abs_sub_le _ (average a G σ) _).trans (add_le_add ?_ le_rfl)
      rw [abs_sub_comm]
      exact ha σ
    _ ≤ _ := by
      rw [integral_add (integrable_const ε) hi, integral_const, probReal_univ, one_smul]
      exact add_le_add_right (integral_average_le ht a G c) ε

private theorem exists_constant {g : SpinConfiguration N → ℝ}
    (he : ∀ E : Set (SpinConfiguration N), MeasurableSet E →
      (∀ x, ∀ᵐ σ ∂ν.toMeasure, shift x σ ∈ E ↔ σ ∈ E) →
      ν.toMeasure E = 0 ∨ ν.toMeasure E = 1)
    (hg : Measurable g) (hi : ∀ x, ∀ᵐ σ ∂ν.toMeasure, g (shift x σ) = g σ) :
    ∃ c, ∀ᵐ σ ∂ν.toMeasure, g σ = c := by
  refine exists_eventuallyEq_const_of_forall_separating (f := g) MeasurableSet ?_
  intro E hE
  have h (x) : ∀ᵐ σ ∂ν.toMeasure, shift x σ ∈ g ⁻¹' E ↔ σ ∈ g ⁻¹' E := by
    filter_upwards [hi x] with σ hσ
    simp only [Set.mem_preimage, hσ]
  rcases he (g ⁻¹' E) (hg hE) h with h0 | h1
  · right
    apply ae_iff.mpr
    simp only [not_not]
    exact h0
  · left
    apply ae_iff.mpr
    change ν.toMeasure (g ⁻¹' E)ᶜ = 0
    rw [prob_compl_eq_one_sub (hg hE), h1, tsub_self]

public theorem tendsto_boxMean_of_ergodic (ht : IsTranslationInvariant ν)
    (he : ∀ E : Set (SpinConfiguration N), MeasurableSet E →
      (∀ x, ∀ᵐ σ ∂ν.toMeasure, shift x σ ∈ E ↔ σ ∈ E) →
      ν.toMeasure E = 0 ∨ ν.toMeasure E = 1)
    (hW : Continuous W) :
    Tendsto (fun a : ℕ => ∫ σ, |boxMean a W σ - (∫ τ, W (τ 0) ∂ν.toMeasure)| ∂ν.toMeasure)
      atTop (𝓝 0) := by
  let F : C(SpinConfiguration N,ℝ) := ⟨fun σ => W (σ 0), hW.comp (continuous_apply 0)⟩
  let A := readingTests F ∩ sameAverage W
  have hF : F ∈ A := by
    refine ⟨⟨F.norm_coe_le_norm, fun _ _ => rfl⟩, ?_⟩
    intro ε hε
    filter_upwards with a σ
    simpa only [average, F, ContinuousMap.coe_mk, shift, add_zero, boxMean, sub_self,
      abs_zero] using hε.le
  have ha : Convex ℝ A := (convex_readingTests F).inter (convex_sameAverage W)
  have hs (x : Site) (G : C(SpinConfiguration N,ℝ)) (hG : G ∈ A) :
      G.comp ⟨_,continuous_shift x⟩ ∈ A :=
    ⟨shift_readingTest x hG.1, shift_sameAverage hW x hG.2⟩
  obtain ⟨g, G, hg, hG, hi, hl⟩ := exists_invariant_approximation ht ha ⟨F, hF⟩ hs
  obtain ⟨c, hc⟩ := exists_constant he hg hi
  have hu : ∀ᵐ σ ∂ν.toMeasure, Tendsto (fun n => G n σ) atTop (𝓝 c) := by
    filter_upwards [hl, hc] with σ hσ heq
    rwa [heq] at hσ
  have hm : (∫ τ, W (τ 0) ∂ν.toMeasure) = c := by
    have ht' := tendsto_integral_of_dominated_convergence (μ := ν.toMeasure)
      (f := fun _ => c) (fun _ => ‖F‖) (fun n => (G n).continuous.aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall (hG n).1.1) hu
    rw [integral_const, probReal_univ, one_smul] at ht'
    exact tendsto_nhds_unique (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => ((hG n).1.2 ν ht).symm)) ht'
  have hd : Tendsto (fun n => ∫ σ, |G n σ - c| ∂ν.toMeasure) atTop (𝓝 0) := by
    have hlimit : ∀ᵐ σ ∂ν.toMeasure, Tendsto (fun n => |G n σ - c|) atTop (𝓝 0) := by
      filter_upwards [hu] with σ hσ
      simpa only [sub_self, abs_zero] using (hσ.sub_const c).abs
    have hbound (n : ℕ) : ∀ᵐ σ ∂ν.toMeasure, ‖|G n σ - c|‖ ≤ ‖F‖ + ‖c‖ := by
      filter_upwards with σ
      rw [Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs]
      exact (norm_sub_le _ _).trans (add_le_add_left ((hG n).1.1 σ) _)
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (μ := ν.toMeasure) (F := fun n σ => |G n σ - c|) (f := fun _ => 0)
      (fun _ => ‖F‖ + ‖c‖)
      (fun n => ((G n).continuous.sub continuous_const).abs.aestronglyMeasurable)
      (integrable_const _) hbound hlimit
  rw [hm, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := (hd.eventually (gt_mem_nhds (half_pos hε))).exists
  filter_upwards [eventually_integral_le ht (hG n).2 c (half_pos hε)] with a ha
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  exact ha.trans_lt ((add_lt_add_right hn _).trans_eq (add_halves ε))

public theorem tendsto_boxMean_of_ergodicGibbs {β : ℝ} (he : IsErgodicGibbsState β ν)
    (hW : Continuous W) :
    Tendsto (fun a : ℕ => ∫ σ, |boxMean a W σ - (∫ τ, W (τ 0) ∂ν.toMeasure)| ∂ν.toMeasure)
      atTop (𝓝 0) :=
  tendsto_boxMean_of_ergodic he.2.1 he.2.2 hW

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
