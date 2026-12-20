module

public import ONModel3D.StatisticalMechanics.Window
public import ONModel3D.StatisticalMechanics.Specification
public import ONModel3D.StatisticalMechanics.Recovery

/-! Continuous unnormalized readings at a fixed pattern, as in
center-plane/diamond.md, lines 38–55 and 79. A single Gibbs update
exhibits their density against the reference spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem continuous_pin_integrand (β : ℝ) (D : Finset Site) (G : C(SpinConfiguration N, ℝ)) :
    Continuous (fun p : SpinConfiguration N × Pattern N D =>
      G (fillRegion D p.1 p.2) * conditionalDensity β D p.1 p.2) :=
  (G.continuous.comp (continuous_fillRegion D)).mul
    ((continuous_conditionalDensity N D).comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))

def pin (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N)) (D : Finset Site)
    (G : C(SpinConfiguration N, ℝ)) : C(Pattern N D, ℝ) :=
  ⟨fun v => ∫ σ, G (fillRegion D σ v) * conditionalDensity β D σ v ∂μ.toMeasure, by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := μ.toMeasure)
        (f := fun v σ => G (fillRegion D σ v) * conditionalDensity β D σ v)
        ((continuous_pin_integrand β D G).comp continuous_swap) isCompact_univ⟩

theorem pin_apply (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N)) (D : Finset Site)
    (G : C(SpinConfiguration N, ℝ)) (v : Pattern N D) :
    pin β μ D G v =
      ∫ σ, G (fillRegion D σ v) * conditionalDensity β D σ v ∂μ.toMeasure := rfl

theorem pin_one (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N)) (D : Finset Site) :
    pin β μ D 1 = windowDensity N D (β, μ) := by
  ext v
  simp only [pin_apply, ContinuousMap.one_apply, one_mul, windowDensity_apply]

theorem pin_nonneg (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N)) (D : Finset Site)
    {G : C(SpinConfiguration N, ℝ)} (hG : ∀ σ, 0 ≤ G σ) (v : Pattern N D) :
    0 ≤ pin β μ D G v :=
  integral_nonneg fun σ => mul_nonneg (hG _) (conditionalDensity_pos β D σ v).le

theorem pin_congr (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N)) (D : Finset Site)
    {G H : C(SpinConfiguration N, ℝ)} (v : Pattern N D)
    (h : ∀ σ, G (fillRegion D σ v) = H (fillRegion D σ v)) :
    pin β μ D G v = pin β μ D H v := by
  simp_rw [pin_apply, h]

def pinCLM (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N)) (D : Finset Site)
    (v : Pattern N D) : C(SpinConfiguration N, ℝ) →L[ℝ] ℝ :=
  let p : C(SpinConfiguration N, SpinConfiguration N) :=
    ⟨fun σ => fillRegion D σ v, (continuous_fillRegion D).comp
      (continuous_id.prodMk continuous_const)⟩
  let w : C(SpinConfiguration N, ℝ) :=
    ⟨fun σ => conditionalDensity β D σ v, (continuous_conditionalDensity N D).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)⟩
  (testIntegral μ.toMeasure).comp
    (((ContinuousLinearMap.mul ℝ C(SpinConfiguration N, ℝ)).flip w).comp
      (ContinuousMap.compCLM ℝ ℝ p))

theorem pinCLM_apply (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N)) (D : Finset Site)
    (v : Pattern N D) (G : C(SpinConfiguration N, ℝ)) :
    pinCLM β μ D v G = pin β μ D G v := rfl

theorem integral_pin (hg : IsGibbsState β μ) (D : Finset Site) (G : C(SpinConfiguration N, ℝ))
    (F : C(Pattern N D, ℝ)) :
    (∫ σ, observe F σ * G σ ∂μ.toMeasure) = ∫ v, F v * pin β μ D G v ∂reference N D := by
  let W := observe F * G
  let f (σ : SpinConfiguration N) (v : Pattern N D) :=
    F v * (G (fillRegion D σ v) * conditionalDensity β D σ v)
  have hf : Continuous f.uncurry :=
    (F.continuous.comp continuous_snd).mul (continuous_pin_integrand β D G)
  refine (integral_update_of_gibbs hg D
    (W.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))).trans ?_
  calc
    _ = ∫ σ, ∫ v, f σ v ∂reference N D ∂μ.toMeasure := by
      apply integral_congr_ae
      filter_upwards with σ
      have hfill (v : Pattern N D) : observe F (fillRegion D σ v) = F v := by
        change F (fun i => fillRegion D σ v i.val) = F v
        simp [fillRegion]
      rw [integral_updateLaw]
      simp only [W, ContinuousMap.mul_apply, f, conditionalDensity, resample,
        finiteExpectation, hfill, ← mul_div_assoc, ← mul_assoc, integral_div]
    _ = ∫ v, ∫ σ, f σ v ∂μ.toMeasure ∂reference N D :=
      integral_integral_swap (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
    _ = _ := by simp only [f, pin_apply, integral_const_mul]

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
end
