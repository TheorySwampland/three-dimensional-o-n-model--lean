module

public import ONModel3D.StatisticalMechanics.Directional.RecordLaw
public import ONModel3D.StatisticalMechanics.Directional.Likelihood
public import ONModel3D.StatisticalMechanics.Specification

/-! Conditioning a DLR state on a finite record. Use the original
resampling identity with its positive observation weight and compare
the resulting two mixtures, as in ising-ii/random.md, line 114. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ}

namespace Channel

variable (M : Channel N β) {U B S : Finset Site} {i j : Site} {b b' : Boundary N}
    {σ τ : SpinConfiguration N} {F : SpinConfiguration N → ℝ}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)}

private theorem resampled (hg : IsGibbsState β μ) (B : Finset Site)
    (G : C(SpinConfiguration N,ℝ)) :
    (∫ σ, G σ ∂μ.toMeasure) = ∫ σ, resample β B G σ ∂μ.toMeasure := by
  rw [integral_update_of_gibbs hg B
    (G.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [integral_updateLaw]

private theorem weight_nonneg (B : Finset Site) (z : M.Record) (σ : SpinConfiguration N) :
    0 ≤ resample β B (M.observation B z) σ := by
  rw [← integral_updateLaw]
  exact integral_nonneg fun _ => (M.likelihood_pos _ _ _).le

theorem post_upper (hg : IsGibbsState β μ) (B : Finset Site) (z : M.Record)
    (G : C(SpinConfiguration N,ℝ)) {r : ℝ} (h : ∀ σ, M.mean B z (exterior σ) σ G ≤ r) :
    (∫ x, G x ∂(M.post B μ z).law.toMeasure) ≤ r := by
  rw [M.post_eq, div_le_iff₀' (M.mass_pos _ _ _)]
  change (∫ x, M.observed B z G x ∂μ.toMeasure) ≤
    (∫ x, M.observation B z x ∂μ.toMeasure) * r
  rw [resampled hg B (M.observed B z G), resampled hg B (M.observation B z), ← integral_mul_const]
  have hi (H : C(SpinConfiguration N,ℝ)) : Integrable (resample β B H) μ.toMeasure :=
    (continuous_resample _ _ _).integrable_of_hasCompactSupport (.of_compactSpace _)
  exact integral_mono (hi _) ((hi _).mul_const _) fun σ =>
    (M.resample_eq B z σ G).trans_le
      (mul_le_mul_of_nonneg_left (h σ) (M.weight_nonneg B z σ))

theorem post_lower (hg : IsGibbsState β μ) (B : Finset Site) (z : M.Record)
    (G : C(SpinConfiguration N,ℝ)) {r : ℝ} (h : ∀ σ, r ≤ M.mean B z (exterior σ) σ G) :
    r ≤ ∫ x, G x ∂(M.post B μ z).law.toMeasure := by
  rw [M.post_eq, le_div_iff₀' (M.mass_pos _ _ _)]
  change (∫ x, M.observation B z x ∂μ.toMeasure) * r ≤ ∫ x, M.observed B z G x ∂μ.toMeasure
  rw [resampled hg B (M.observed B z G), resampled hg B (M.observation B z), ← integral_mul_const]
  have hi (H : C(SpinConfiguration N,ℝ)) : Integrable (resample β B H) μ.toMeasure :=
    (continuous_resample _ _ _).integrable_of_hasCompactSupport (.of_compactSpace _)
  exact integral_mono ((hi _).mul_const _) (hi _) fun σ =>
    (mul_le_mul_of_nonneg_left (h σ) (M.weight_nonneg B z σ)).trans_eq (M.resample_eq B z σ G).symm

theorem post_le (hb : 0 ≤ β) (hg : IsGibbsState β μ) (hg' : IsGibbsState β ν)
    (hs : S ⊆ B) (z : M.Record) (G : C(SpinConfiguration N,ℝ))
    (hd : DependsOn (⇑G) (S : Set Site)) (hp : ∀ x, 0 ≤ G x) :
    (∫ x, G x ∂(M.post B μ z).law.toMeasure) ≤
      Real.exp (M.charge B S z) * ∫ x, G x ∂(M.post B ν z).law.toMeasure := by
  refine M.post_upper hg B z G fun σ => ?_
  rw [← div_le_iff₀' (Real.exp_pos _)]
  refine M.post_lower hg' B z G fun τ => ?_
  rw [div_le_iff₀' (Real.exp_pos _)]
  exact M.mean_le hb hs z (exterior σ) (exterior τ) σ τ G.continuous hd hp

theorem post_sub_le (hb : 0 ≤ β) (hg : IsGibbsState β μ) (hg' : IsGibbsState β ν)
    (hs : S ⊆ B) (z : M.Record) (G : C(SpinConfiguration N,ℝ))
    (hd : DependsOn (⇑G) (S : Set Site)) (hr : ∀ x, G x ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, G x ∂(M.post B μ z).law.toMeasure) -
      (∫ x, G x ∂(M.post B ν z).law.toMeasure) ≤ M.price B S z := by
  rw [sub_le_iff_le_add]
  refine M.post_upper hg B z G fun σ => ?_
  rw [← sub_le_iff_le_add']
  refine M.post_lower hg' B z G fun τ => ?_
  rw [sub_le_comm, M.mean_independent hs z (exterior τ) τ σ hd]
  exact le_of_abs_le (M.stability_full hb B z (exterior σ) (exterior τ) σ G.continuous hd hr)

end Channel

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
