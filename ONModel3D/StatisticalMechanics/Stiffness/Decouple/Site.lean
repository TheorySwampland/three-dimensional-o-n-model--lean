module

public import ONModel3D.StatisticalMechanics.Stiffness.Statement
public import ONModel3D.StatisticalMechanics.SingleSite
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The conditional law of one spin given all others has a continuous density,
which only reads the neighbours and has positive lower and upper bounds. In a Gibbs
state a pair of the old and a new conditional spin is exchangeable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple

open Filter MeasureTheory Function
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {x : Site} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The interaction of a spin u at x with the neighbours of x. -/
def tie (x : Site) (u : Spin N) (σ : SpinConfiguration N) : ℝ :=
  ∑ e ∈ incidentBonds {x}, ⟪(update σ x u e.1).val, (update σ x u (target e)).val⟫_ℝ

/-- The density of the spin at x given the other spins. -/
def odds (β : ℝ) (x : Site) (u : Spin N) (σ : SpinConfiguration N) : ℝ :=
  Real.exp (β * tie x u σ) / ∫ w, Real.exp (β * tie x w σ) ∂sphereLaw N

theorem continuous_replace (x : Site) :
    Continuous fun p : Spin N × SpinConfiguration N => update p.2 x p.1 :=
  continuous_snd.update x continuous_fst

theorem continuous_tie (x : Site) :
    Continuous fun p : Spin N × SpinConfiguration N => tie x p.1 p.2 :=
  continuous_finsetSum _ fun e _ =>
    (continuous_subtypeVal.comp ((continuous_apply e.1).comp (continuous_replace x))).inner (𝕜 := ℝ)
      (continuous_subtypeVal.comp ((continuous_apply (target e)).comp (continuous_replace x)))

theorem tie_update (x : Site) (u w : Spin N) (σ : SpinConfiguration N) :
    tie x u (update σ x w) = tie x u σ := by simp only [tie, update_idem]

theorem card_incident_singleton (x : Site) : (incidentBonds {x}).card ≤ 6 := by
  unfold incidentBonds
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add_left Finset.card_image_le _).trans ?_)
  simp

theorem abs_tie_le (x : Site) (u : Spin N) (σ : SpinConfiguration N) : |tie x u σ| ≤ 6 := by
  have h (e : Site × Fin 3) :
      |⟪(update σ x u e.1).val, (update σ x u (target e)).val⟫_ℝ| ≤ 1 := by
    refine (abs_real_inner_le_norm _ _).trans_eq ?_
    rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun e _ => h e).trans ?_)
  rw [nsmul_eq_mul, mul_one]
  exact_mod_cast card_incident_singleton x

theorem continuous_total (β : ℝ) (x : Site) : Continuous fun σ : SpinConfiguration N =>
    ∫ w, Real.exp (β * tie x w σ) ∂sphereLaw N := by
  have h : Continuous fun p : SpinConfiguration N × Spin N => Real.exp (β * tie x p.2 p.1) :=
    (continuous_const.mul ((continuous_tie x).comp continuous_swap)).rexp
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := sphereLaw N)
      (f := fun σ w => Real.exp (β * tie x w σ)) h isCompact_univ

theorem integrable_sphere {f : Spin N → ℝ} (hf : Continuous f) : Integrable f (sphereLaw N) :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem continuous_tie_left (x : Site) (σ : SpinConfiguration N) :
    Continuous fun u : Spin N => tie x u σ :=
  Continuous.comp (g := fun p : Spin N × SpinConfiguration N => tie x p.1 p.2)
    (f := fun u => (u, σ)) (continuous_tie x) (Continuous.prodMk_left σ)

theorem total_mem (β : ℝ) (x : Site) (σ : SpinConfiguration N) :
    ∫ w, Real.exp (β * tie x w σ) ∂sphereLaw N ∈
      Set.Icc (Real.exp (-(6 * |β|))) (Real.exp (6 * |β|)) := by
  have h (w : Spin N) : |β * tie x w σ| ≤ 6 * |β| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_tie_le x w σ) (abs_nonneg β)
  have hi : Integrable (fun w => Real.exp (β * tie x w σ)) (sphereLaw N) :=
    integrable_sphere (continuous_const.mul (continuous_tie_left x σ)).rexp
  have hc (c : ℝ) : ∫ _, c ∂sphereLaw N = c := by simp
  refine ⟨?_, ?_⟩
  · rw [← hc (Real.exp _)]
    exact integral_mono (integrable_const _) hi fun w => Real.exp_le_exp.mpr (abs_le.mp (h w)).1
  · rw [← hc (Real.exp (6 * |β|))]
    exact integral_mono hi (integrable_const _) fun w => Real.exp_le_exp.mpr (abs_le.mp (h w)).2

theorem total_pos (β : ℝ) (x : Site) (σ : SpinConfiguration N) :
    0 < ∫ w, Real.exp (β * tie x w σ) ∂sphereLaw N := (Real.exp_pos _).trans_le (total_mem β x σ).1

theorem continuous_odds (β : ℝ) (x : Site) :
    Continuous fun p : Spin N × SpinConfiguration N => odds β x p.1 p.2 :=
  (continuous_const.mul (continuous_tie x)).rexp.div ((continuous_total β x).comp continuous_snd)
    fun p => (total_pos β x p.2).ne'

theorem odds_pos (β : ℝ) (x : Site) (u : Spin N) (σ : SpinConfiguration N) : 0 < odds β x u σ :=
  div_pos (Real.exp_pos _) (total_pos β x σ)

theorem odds_update (β : ℝ) (x : Site) (u w : Spin N) (σ : SpinConfiguration N) :
    odds β x u (update σ x w) = odds β x u σ := by simp only [odds, tie_update]

theorem integral_odds (β : ℝ) (x : Site) (σ : SpinConfiguration N) :
    ∫ u, odds β x u σ ∂sphereLaw N = 1 := by
  simp only [odds]
  rw [integral_div, div_self (total_pos β x σ).ne']

theorem odds_le (β : ℝ) (x : Site) (u : Spin N) (σ : SpinConfiguration N) :
    odds β x u σ ≤ Real.exp (12 * |β|) := by
  have h := (abs_le.mp (abs_tie_le x u σ))
  have h1 : β * tie x u σ ≤ 6 * |β| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_tie_le x u σ) (abs_nonneg β)
  rw [odds, div_le_iff₀ (total_pos β x σ)]
  calc _ ≤ Real.exp (6 * |β|) := Real.exp_le_exp.mpr h1
    _ = Real.exp (12 * |β|) * Real.exp (-(6 * |β|)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (total_mem β x σ).1 (Real.exp_pos _).le

theorem one_le_odds (β : ℝ) (x : Site) (u : Spin N) (σ : SpinConfiguration N) :
    1 ≤ Real.exp (12 * |β|) * odds β x u σ := by
  have h1 : -(6 * |β|) ≤ β * tie x u σ := by
    refine (neg_le_neg ?_).trans (neg_abs_le _)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_tie_le x u σ) (abs_nonneg β)
  rw [odds, ← mul_div_assoc, one_le_div (total_pos β x σ)]
  calc _ ≤ Real.exp (6 * |β|) := (total_mem β x σ).2
    _ = Real.exp (12 * |β|) * Real.exp (-(6 * |β|)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (Real.exp_pos _).le

/-- Averages of a continuous function over the conditional law of one spin. -/
theorem resample_singleton (β : ℝ) (x : Site) (F : C(SpinConfiguration N, ℝ))
    (σ : SpinConfiguration N) :
    resample β {x} F σ = ∫ u, odds β x u σ * F (update σ x u) ∂sphereLaw N := by
  have hw (u : Spin N) : weight β {x} (fun z => (σ z).val) (fun _ => u) =
      Real.exp (β * tie x u σ) := by
    rw [weight_fill, fill_singleton]
    rfl
  have h1 : ∫ η, F (fillRegion {x} σ η) * weight β {x} (fun z => (σ z).val) η ∂reference N {x} =
      ∫ u, F (update σ x u) * Real.exp (β * tie x u σ) ∂sphereLaw N := by
    rw [integral_reference_singleton]
    simp only [hw, fill_singleton]
  have h2 : ∫ η, weight β {x} (fun z => (σ z).val) η ∂reference N {x} =
      ∫ u, Real.exp (β * tie x u σ) ∂sphereLaw N := by
    rw [integral_reference_singleton]
    simp only [hw]
  change (∫ η, F (fillRegion {x} σ η) * weight β {x} (fun z => (σ z).val) η ∂reference N {x}) /
    ∫ η, weight β {x} (fun z => (σ z).val) η ∂reference N {x} = _
  rw [h1, h2, ← integral_div]
  exact integral_congr_ae (Eventually.of_forall fun u => by simp only [odds]; ring)

/-- The joint law of a configuration and a uniform spin, weighted by the density. -/
def renewal (β : ℝ) (x : Site) (ν : ProbabilityMeasure (SpinConfiguration N)) :
    Measure (Spin N × SpinConfiguration N) :=
  ((sphereLaw N).prod ν.toMeasure).withDensity fun p => ENNReal.ofReal (odds β x p.1 p.2)

theorem integral_renewal (β : ℝ) (x : Site) (ν : ProbabilityMeasure (SpinConfiguration N))
    (F : Spin N × SpinConfiguration N → ℝ) : ∫ p, F p ∂renewal β x ν =
      ∫ p, odds β x p.1 p.2 * F p ∂(sphereLaw N).prod ν.toMeasure := by
  rw [renewal, integral_withDensity_eq_integral_toReal_smul
    (continuous_odds β x).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [ENNReal.toReal_ofReal (odds_pos β x p.1 p.2).le, smul_eq_mul]

theorem integrable_prod {F : Spin N × SpinConfiguration N → ℝ} (hF : Continuous F) :
    Integrable F ((sphereLaw N).prod ν.toMeasure) :=
  hF.integrable_of_hasCompactSupport (.of_compactSpace _)

instance : IsProbabilityMeasure (renewal β x ν) := by
  constructor
  rw [renewal, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_prod (continuous_odds β x))
      (Eventually.of_forall fun p => (odds_pos β x p.1 p.2).le)]
  have h := integral_prod_symm (μ := sphereLaw N) (ν := ν.toMeasure)
    (fun p => odds β x p.1 p.2) (integrable_prod (continuous_odds β x))
  simp only [integral_odds, integral_const, probReal_univ, one_smul] at h
  rw [h, ENNReal.ofReal_one]

/-- The renewed configuration has the law of the Gibbs state. -/
theorem map_renewal (hg : IsGibbsState β ν) (x : Site) :
    (renewal β x ν).map (fun p => update p.2 x p.1) = ν.toMeasure := by
  have hc := continuous_replace (N := N) x
  have := (Measure.isProbabilityMeasure_map_iff (μ := renewal β x ν)
    hc.measurable.aemeasurable).mpr inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun G => ?_
  rw [integral_map hc.measurable.aemeasurable G.continuous.aestronglyMeasurable, integral_renewal]
  refine (integral_prod_symm (fun p => odds β x p.1 p.2 * G (update p.2 x p.1))
    (integrable_prod ((continuous_odds β x).mul (G.continuous.comp hc)))).trans ?_
  let F : C(SpinConfiguration N, ℝ) := G.toContinuousMap
  have h := integral_update_of_gibbs hg {x} (F := F)
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  simp only [integral_updateLaw, resample_singleton] at h
  exact h.symm

theorem integral_renew (hg : IsGibbsState β ν) (x : Site) {F : SpinConfiguration N → ℝ}
    (hF : AEStronglyMeasurable F ν.toMeasure) :
    ∫ p, F (update p.2 x p.1) ∂renewal β x ν = ∫ σ, F σ ∂ν.toMeasure := by
  have hc := continuous_replace (N := N) x
  have h := integral_map (μ := renewal β x ν) hc.measurable.aemeasurable (f := F)
    (by rwa [map_renewal hg])
  rw [map_renewal hg] at h
  exact h.symm

theorem map_snd_renewal (β : ℝ) (x : Site) (ν : ProbabilityMeasure (SpinConfiguration N)) :
    (renewal β x ν).map Prod.snd = ν.toMeasure := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := renewal β x ν)
    measurable_snd.aemeasurable).mpr inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun G => ?_
  rw [integral_map measurable_snd.aemeasurable G.continuous.aestronglyMeasurable, integral_renewal]
  refine (integral_prod_symm (fun p => odds β x p.1 p.2 * G p.2)
    (integrable_prod ((continuous_odds β x).mul (G.continuous.comp continuous_snd)))).trans ?_
  simp only [integral_mul_const, integral_odds, one_mul]

theorem integral_keep (β : ℝ) (x : Site) {F : SpinConfiguration N → ℝ}
    (hF : AEStronglyMeasurable F ν.toMeasure) :
    ∫ p, F p.2 ∂renewal β x ν = ∫ σ, F σ ∂ν.toMeasure := by
  have h := integral_map (μ := renewal β x ν) measurable_snd.aemeasurable (f := F)
    (by rwa [map_snd_renewal])
  rw [map_snd_renewal] at h
  exact h.symm

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple
end
