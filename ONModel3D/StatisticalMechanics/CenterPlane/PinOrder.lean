module

public import ONModel3D.StatisticalMechanics.CenterPlane.Pin
public import ONModel3D.StatisticalMechanics.LayerChain.Marginal

/-! Continuous window densities turn comparisons against nonnegative
tests into pointwise bounds, including at prescribed patterns of zero
probability. See center-plane/diamond.md, lines 38–55 and 79. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory

theorem le_of_density_tests {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ρ : Measure X) [IsFiniteMeasure ρ]
    [ρ.IsOpenPosMeasure] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ F : C(X, ℝ), (∀ v, 0 ≤ F v) →
      (∫ x, F x * f x ∂ρ) ≤ ∫ x, F x * g x ∂ρ) : ∀ v, f v ≤ g v := by
  let F : C(X, ℝ) := ⟨fun x => max (f x - g x) 0, (hf.sub hg).max continuous_const⟩
  have hF (x) : 0 ≤ F x := le_max_right _ _
  have hle (x) : F x * g x ≤ F x * f x := by
    rcases le_total (g x) (f x) with h | h
    · exact mul_le_mul_of_nonneg_left h (hF x)
    · have hz : F x = 0 := max_eq_right (sub_nonpos.mpr h)
      simp [hz]
  have hc : Continuous (fun x => F x * g x) := F.continuous.mul hg
  have hd : Continuous (fun x => F x * f x) := F.continuous.mul hf
  have hi : Integrable (fun x => F x * g x) ρ :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun x => F x * f x) ρ :=
    hd.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hae := (integral_eq_iff_of_ae_le hi hj (ae_of_all _ hle)).mp
    ((integral_mono hi hj hle).antisymm (he F hF))
  intro v
  by_contra! hv
  have hp : 0 < F v := (sub_pos.mpr hv).trans_le (le_max_left _ _)
  exact (mul_lt_mul_of_pos_left hv hp).ne (congrFun ((hc.ae_eq_iff_eq ρ hd).mp hae) v)

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {D : Finset Site} {G H : C(SpinConfiguration N, ℝ)}

theorem pin_le_of_tests (hg : IsGibbsState β μ) (hs : IsGibbsState β ν)
    (he : ∀ F : C(Pattern N D, ℝ), (∀ v, 0 ≤ F v) →
      (∫ σ, observe F σ * G σ ∂μ.toMeasure) ≤ ∫ σ, observe F σ * H σ ∂ν.toMeasure) :
    ∀ v, pin β μ D G v ≤ pin β ν D H v := by
  have : (reference N D).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : ↥D => sphereLaw N)
  refine le_of_density_tests (reference N D) (pin β μ D G).continuous
    (pin β ν D H).continuous ?_
  intro F hF
  rw [← integral_pin hg, ← integral_pin hs]
  exact he F hF

theorem pin_eq_of_tests (hg : IsGibbsState β μ) (hs : IsGibbsState β ν)
    (he : ∀ F : C(Pattern N D, ℝ),
      (∫ σ, observe F σ * G σ ∂μ.toMeasure) = ∫ σ, observe F σ * H σ ∂ν.toMeasure) :
    pin β μ D G = pin β ν D H := by
  have : (reference N D).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : ↥D => sphereLaw N)
  refine DFunLike.coe_injective (LayerChain.eq_of_density_tests (reference N D)
    (pin β μ D G).continuous (pin β ν D H).continuous ?_)
  intro F
  rw [← integral_pin hg, ← integral_pin hs]
  exact he F

theorem pin_eq_of_agreesOn (hg : IsGibbsState β μ) (hs : IsGibbsState β ν)
    (ha : AgreesOn μ.toMeasure ν.toMeasure (D : Set Site)) (G : C(SpinConfiguration N, ℝ))
    (hd : DependsOn (⇑G) (D : Set Site)) : pin β μ D G = pin β ν D G := by
  refine pin_eq_of_tests hg hs fun F => ha (observe F * G) ?_
  intro σ τ he
  exact congrArg₂ (· * ·) (congrArg F (funext fun i => he i.val i.property)) (hd he)

theorem windowDensity_eq_of_agreesOn (hg : IsGibbsState β μ) (hs : IsGibbsState β ν)
    (ha : AgreesOn μ.toMeasure ν.toMeasure (D : Set Site)) :
    windowDensity N D (β, μ) = windowDensity N D (β, ν) := by
  rw [← pin_one, ← pin_one]
  exact pin_eq_of_agreesOn hg hs ha 1 (fun _ _ _ => rfl)

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
