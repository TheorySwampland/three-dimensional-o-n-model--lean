module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

/-! A finite-volume entropy comparison for the layer chain,
center-plane/short.md, lines 9–24. The density identities are needed
only for continuous real tests. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open MeasureTheory

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] (μ ν ρ : Measure X) [IsProbabilityMeasure μ]

private theorem nonpos_of_exp {f : X → ℝ} (hf : Continuous f)
    (he : (∫ x, Real.exp (f x) ∂μ) ≤ 1) : (∫ x, f x ∂μ) ≤ 0 := by
  have hi := hf.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have h := (integral_mono (hi.add (integrable_const (1 : ℝ)))
    (hf.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun x => Real.add_one_le_exp (f x))).trans he
  rw [integral_add' hi (integrable_const _), integral_const, probReal_univ, one_smul] at h
  linarith only [h]

/-- The exponential test is normalized against the second law. -/
theorem integral_le_log_density (q d H : C(X, ℝ))
    (hq : ∀ x, 0 < q x) (hd : ∀ x, 0 < d x)
    (hμ : ∀ F : C(X, ℝ), (∫ x, F x ∂μ) = ∫ x, F x * q x ∂ρ)
    (hν : ∀ F : C(X, ℝ), (∫ x, F x ∂ν) = ∫ x, F x * d x ∂ρ)
    (hH : (∫ x, Real.exp (H x) ∂ν) ≤ 1) :
    (∫ x, H x ∂μ) ≤ (∫ x, Real.log (q x) ∂μ) - ∫ x, Real.log (d x) ∂μ := by
  have hq' := q.continuous.log (fun x => (hq x).ne')
  have hd' := d.continuous.log (fun x => (hd x).ne')
  let f (x : X) := H x + Real.log (d x) - Real.log (q x)
  have hf : Continuous f := (H.continuous.add hd').sub hq'
  have he : (∫ x, Real.exp (f x) ∂μ) ≤ 1 := by
    refine (hμ ⟨_, hf.rexp⟩).trans_le ?_
    refine le_trans (le_of_eq ?_) ((hν ⟨_, H.continuous.rexp⟩).symm.trans_le hH)
    apply integral_congr_ae
    filter_upwards with x
    change Real.exp (f x) * q x = Real.exp (H x) * d x
    unfold f
    rw [Real.exp_sub, Real.exp_add, Real.exp_log (hd x), Real.exp_log (hq x),
      div_mul_cancel₀ _ (hq x).ne']
  have h := nonpos_of_exp μ hf he
  have hi := H.continuous.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have hj := hd'.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have hk := hq'.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  unfold f at h
  rw [integral_sub (f := fun x => H x + Real.log (d x)) (hi.add hj) hk, integral_add hi hj] at h
  exact le_sub_iff_add_le.mpr (sub_nonpos.mp h)

theorem integral_le_two_mul [IsProbabilityMeasure ν] (q d E H : C(X, ℝ))
    (hq : ∀ x, 0 < q x) (hd : ∀ x, 0 < d x)
    (hμ : ∀ F : C(X, ℝ), (∫ x, F x ∂μ) = ∫ x, F x * q x ∂ρ)
    (hν : ∀ F : C(X, ℝ), (∫ x, F x ∂ν) = ∫ x, F x * d x ∂ρ)
    (hlog : (∫ x, Real.log (q x) ∂μ) = ∫ x, Real.log (q x) ∂ν)
    (hE : (∫ x, E x ∂μ) = ∫ x, E x ∂ν)
    {K : ℝ} (hK : ∀ x, |Real.log (d x) - E x| ≤ K)
    (hH : (∫ x, Real.exp (H x) ∂ν) ≤ 1) : (∫ x, H x ∂μ) ≤ 2 * K := by
  have h₁ := integral_le_log_density μ ν ρ q d H hq hd hμ hν hH
  have h₂ := integral_le_log_density ν μ ρ d q 0 hd hq hν hμ (by simp)
  simp only [ContinuousMap.zero_apply, integral_zero] at h₂
  have herr (τ : Measure X) [IsProbabilityMeasure τ] :
      |(∫ x, Real.log (d x) ∂τ) - (∫ x, E x ∂τ)| ≤ K := by
    have hc := d.continuous.log (fun x => (hd x).ne')
    rw [← integral_sub (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      (E.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)), ← Real.norm_eq_abs]
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := τ) (f := fun x => Real.log (d x) - E x)
        (C := K) (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hK x)
  linarith only [h₁, h₂, hlog, hE, (abs_le.mp (herr μ)).1, (abs_le.mp (herr ν)).2]

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
end
