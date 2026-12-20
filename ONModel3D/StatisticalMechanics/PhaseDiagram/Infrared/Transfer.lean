module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Insertion
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Boundary
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
import Mathlib.Analysis.Convex.Integral

/-! Transfer of periodic product bounds to stationary Gibbs states. Each
packing is kept fixed while the periodic quotient grows. The surface
cost then vanishes as the number of packed translates tends to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open XY.Current (Packing packing)

variable {N : ℕ+} {β b : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}
  {D : SpinConfiguration N → ℝ} {V : Finset Site}

private theorem exp_integral_log_le (ht : IsTranslationInvariant μ)
    (hc : Continuous D) (hp : ∀ σ, 0 < D σ) {m : ℕ} (a : Fin m → Site) :
    Real.exp (m * ∫ σ, Real.log (D σ) ∂μ.toMeasure) ≤
      ∫ σ, ∏ i, D (shift (a i) σ) ∂μ.toMeasure := by
  let f (σ : SpinConfiguration N) := ∑ i, Real.log (D (shift (a i) σ))
  have hlog : Continuous (fun σ => Real.log (D σ)) := hc.log (fun σ => (hp σ).ne')
  have hcont : Continuous f :=
    continuous_finsetSum _ fun i _ => hlog.comp (continuous_shift (a i))
  have h := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (μ := μ.toMeasure) (f := f) (Eventually.of_forall fun _ => Set.mem_univ _)
    (hcont.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hcont.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  have he (i : Fin m) :
      (∫ σ, Real.log (D (shift (a i) σ)) ∂μ.toMeasure) = ∫ σ, Real.log (D σ) ∂μ.toMeasure := by
    rw [← integral_translate (a i) μ hlog,(translationInvariant_iff μ).mp ht]
  unfold f at h
  have hi (i : Fin m) : Integrable (fun σ => Real.log (D (shift (a i) σ))) μ.toMeasure :=
    (hlog.comp (continuous_shift (a i))).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_finsetSum _ (fun i _ => hi i)] at h
  simpa only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Real.exp_sum,Real.exp_log (hp _)] using h

theorem integral_log_le_of_periodic_bound (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) (hc : Continuous D) (hp : ∀ σ, 0 < D σ)
    (hd : DependsOn D (V : Set Site)) (P : Packing V)
    (hb : 0 < b)
    (h : ∀ n, ∀ᶠ k in atTop,
      (∫ σ, ∏ i, D (shift (P.shift n i) σ)
        ∂(torusState N β (dyadicProjection k)).toMeasure) ≤ b ^ P.count n) :
    (∫ σ, Real.log (D σ) ∂μ.toMeasure) ≤ Real.log b := by
  have hlim := (P.ratio.const_mul (248 * |β|)).add_const (Real.log b)
  rw [mul_zero,zero_add] at hlim
  refine ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  let F (σ : SpinConfiguration N) := ∏ i, D (shift (P.shift n i) σ)
  have hcont : Continuous F := continuous_finsetProd _ fun i _ =>
    hc.comp (continuous_shift (P.shift n i))
  have hn : ∀ σ, 0 ≤ F σ := fun σ => Finset.prod_nonneg fun _ _ => (hp _).le
  obtain ⟨r,hi,ho⟩ := P.cubes n
  have hd' : DependsOn F (box (r+1) : Set Site) := by
    intro σ τ he
    apply Finset.prod_congr rfl
    intro i _
    apply hd
    intro x hx
    apply he
    rw [← ho]
    exact P.inner_subset n (P.window_subset n i ((mem_move _ x).mpr hx))
  obtain ⟨k,hk,hb'⟩ := ((eventually_integral_le_torus hg r hcont hn hd').and (h n)).exists
  have hh := (exp_integral_log_le ht hc hp (P.shift n)).trans
    (hk.trans (mul_le_mul_of_nonneg_left hb' (Real.exp_pos _).le))
  have hl := Real.log_le_log (Real.exp_pos _) hh
  rw [Real.log_exp,Real.log_mul (Real.exp_pos _).ne' (pow_pos hb _).ne',
    Real.log_exp,Real.log_pow,← hi,← ho] at hl
  have hn' : (0 : ℝ) < P.count n := by exact_mod_cast P.positive n
  change _ ≤ 248 * |β| * (((P.outer n \ P.inner n).card : ℝ) / P.count n) + Real.log b
  rw [← mul_div_assoc,← sub_le_iff_le_add,le_div_iff₀ hn']
  linarith only [hl]

theorem integral_le_of_periodic_products (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) (hc : Continuous D) (hp : ∀ σ, 0 ≤ D σ)
    (hd : DependsOn D (V : Set Site)) (P : Packing V) (hb : 0 ≤ b)
    (h : ∀ n (S : Finset (Fin (P.count n))), ∀ᶠ k in atTop,
      (∫ σ, ∏ i ∈ S, D (shift (P.shift n i) σ)
        ∂(torusState N β (dyadicProjection k)).toMeasure) ≤ b ^ S.card) :
    (∫ σ, D σ ∂μ.toMeasure) ≤ b := by
  apply integral_le_of_log_one_add _ D hc hp hb
  intro t ht'
  refine integral_log_le_of_periodic_bound (D := fun σ => 1 + t * D σ) ht hg
    (continuous_const.add (continuous_const.mul hc))
    (fun σ => add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht'.le (hp σ)))
    (fun _ _ he => congrArg (fun d => 1 + t * d) (hd he)) P (by positivity) ?_
  intro n
  filter_upwards [eventually_all.mpr (h n)] with k hk
  simpa only [Fintype.card_fin] using
    integral_prod_one_add_le (torusState N β (dyadicProjection k)).toMeasure
      (fun i σ => D (shift (P.shift n i) σ))
      (fun i => hc.comp (continuous_shift _)) hk ht'.le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
