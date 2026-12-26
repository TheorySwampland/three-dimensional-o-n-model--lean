module

public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Patch
import Mathlib.Tactic

/-! An explicit error estimate for the local resampling identities under a quadratic tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical

open MeasureTheory Finset
open scoped InnerProductSpace

open PhaseDiagram

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T}
  {Λ S : Finset Site} (β s : ℝ)

def centered (β : ℝ) (Λ : Finset Site) (F : C(Pattern N S,ℝ)) : C(SpinConfiguration N,ℝ) :=
  ⟨fun σ => observe F σ - resample β Λ (observe F) σ,
    (observe F).continuous.sub (continuous_resample _ _ _)⟩

theorem cancel (hp : Set.InjOn p (↑(neighborhood Λ ∪ S) : Set Site)) (F : C(Pattern N S,ℝ)) :
    (∫ σ, centered β Λ F (extendPeriod p σ) * Real.exp (outside p Λ s σ)
      ∂(torusLaw N β p).toMeasure) = 0 := by
  rw [integral_torusLaw]
  apply div_eq_zero_iff.mpr
  left
  have hn : Set.InjOn p (neighborhood Λ : Set Site) := hp.mono Finset.subset_union_left
  let j := patchEmbedding p Λ (hn.mono (subset_neighborhood Λ))
  apply integral_spinProduct_zero_of_overwrite j
  · exact ((((centered β Λ F).continuous.comp (continuous_extendPeriod N p)).mul
      (continuous_outside N p Λ s).rexp).mul
      (continuous_torusWeight N β p)).integrable_of_hasCompactSupport (.of_compactSpace _)
  intro σ
  obtain ⟨c,hc⟩ := factor_torusWeight β hn σ
  have he (η : Pattern N Λ) :
      centered β Λ F (extendPeriod p (overwrite j σ η)) =
        centered β Λ F (fillRegion Λ (extendPeriod p σ) η) :=
    overwrite_local_identity β hp F σ η
  have hz := congrArg (fun x : ℝ => x * (c * Real.exp (outside p Λ s σ)))
    (integral_centered β Λ (observe F) (extendPeriod p σ))
  rw [zero_mul, ← integral_mul_const] at hz
  refine Eq.trans ?_ hz
  apply integral_congr_ae
  filter_upwards with η
  rw [he]
  dsimp only [j]
  rw [hc, outside_overwrite]
  dsimp only [centered, ContinuousMap.coe_mk]
  ring

theorem resample_bound (hp : Set.InjOn p (↑(neighborhood Λ ∪ S) : Set Site))
    (F : C(Pattern N S,ℝ)) :
    ‖∫ σ, centered β Λ F σ ∂(state N β p s).toMeasure‖ ≤
      ‖centered β Λ F‖ * (Real.exp (|s| / Fintype.card T * (2 * Λ.card)) - 1) := by
  let G (σ : PeriodicConfig N T) := centered β Λ F (extendPeriod p σ)
  let R (σ : PeriodicConfig N T) := Real.exp (outside p Λ s σ - source s σ)
  let μ := (law N β p s).toMeasure
  have hg : Continuous G := (centered β Λ F).continuous.comp (continuous_extendPeriod N p)
  have hr : Continuous R := ((continuous_outside N p Λ s).sub (continuous_source s)).rexp
  have hgr : Continuous (fun σ => G σ * R σ) := hg.mul hr
  have hz : (∫ σ, G σ * R σ ∂μ) = 0 := by
    rw [show μ = (law N β p s).toMeasure from rfl, integral_law]
    refine div_eq_zero_iff.mpr (.inl (Eq.trans ?_ (cancel β s hp F)))
    apply integral_congr_ae
    filter_upwards with σ
    dsimp only [G, R]
    rw [mul_assoc, ← Real.exp_add, sub_add_cancel]
  rw [state, integral_periodLaw _ _ (centered β Λ F).continuous]
  change ‖∫ σ, G σ ∂μ‖ ≤ _
  rw [← sub_zero (∫ σ, G σ ∂μ), ← hz, ← integral_sub
    (hg.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hgr.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine (norm_integral_le_of_norm_le_const (C := ‖centered β Λ F‖ *
    (Real.exp (|s| / Fintype.card T * (2 * Λ.card)) - 1)) ?_).trans_eq (by simp [μ])
  filter_upwards with σ
  rw [Real.norm_eq_abs, ← mul_one (G σ), mul_assoc (G σ) 1, one_mul,
    ← mul_sub, abs_mul]
  exact mul_le_mul ((centered β Λ F).norm_coe_le_norm _)
    (exp_error (outside_bound p Λ s σ)) (abs_nonneg _) (norm_nonneg _)


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical
end
