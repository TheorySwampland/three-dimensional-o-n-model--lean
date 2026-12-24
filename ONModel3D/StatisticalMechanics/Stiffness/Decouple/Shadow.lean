module

public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Bessel
public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Correlate
public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Limit

/-! The predictions of one centered function from the single spins of a box of
radius n. The sum of their mean squares is at most a multiple of n ^ 2 times the
mean square of the function, since functions of different spins are nearly
orthogonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple

open MeasureTheory ProbabilityTheory
open QuantumFieldTheory.SpinField.Critical (contactWeight contactWeight_nonneg contactWeight_row)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The mean square of a function of one spin and its uniform mean square. -/
theorem level_le (hg : IsGibbsState β ν) (A : C(Spin N, ℝ)) (x : Site) :
    level ν A x ≤ Real.exp (12 * |β|) * ∫ s, A s ^ 2 ∂sphereLaw N := by
  have hc : Continuous fun σ : SpinConfiguration N => A (σ x) ^ 2 :=
    (A.continuous.comp (continuous_apply x)).pow 2
  have h1 := integral_mul_site hg x 1 (A := fun s => A s ^ 2) (A.continuous.pow 2)
  simp only [ContinuousMap.one_apply, one_mul] at h1
  rw [level, h1, ← integral_const_mul]
  refine integral_mono (integrable_sphere ((continuous_shadow β ν x 1).mul (A.continuous.pow 2)))
    (integrable_sphere (continuous_const.mul (A.continuous.pow 2))) fun s => ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h2 : ∀ σ, probe β x 1 s σ ≤ Real.exp (12 * |β|) := fun σ => by
    change odds β x s σ * 1 ≤ _
    rw [mul_one]
    exact odds_le β x s σ
  have h3 := integral_mono (μ := ν.toMeasure)
    ((probe β x 1 s).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_const (Real.exp (12 * |β|))) h2
  rw [integral_const, probReal_univ, one_smul] at h3
  exact h3

theorem sum_shadow_sq_le (hβ : 0 < β) (hν : IsPhase β ν) (X : C(SpinConfiguration N, ℝ))
    (hX : ∫ σ, X σ ∂ν.toMeasure = 0) (n : ℕ) :
    ∑ x ∈ box n, ∫ s, shadow β ν x X s ^ 2 ∂sphereLaw N ≤
      9750 * Real.exp (12 * |β|) * (2 * n + 1) ^ 2 * ∫ σ, X σ ^ 2 ∂ν.toMeasure := by
  let A (x : Site) : C(Spin N, ℝ) := ⟨shadow β ν x X, continuous_shadow β ν x X⟩
  let G (x : Site) := ∫ s, A x s ^ 2 ∂sphereLaw N
  let f (x : Site) (σ : SpinConfiguration N) := A x (σ x) - ∫ τ, A x (τ x) ∂ν.toMeasure
  let c := Real.exp (12 * |β|)
  let V := ∫ σ, X σ ^ 2 ∂ν.toMeasure
  have hc : 0 < c := Real.exp_pos _
  have cA (x : Site) : Continuous fun σ : SpinConfiguration N => A x (σ x) :=
    (A x).continuous.comp (continuous_apply x)
  have hm {F : SpinConfiguration N → ℝ} (hF : Continuous F) : MemLp F 2 ν.toMeasure :=
    hF.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hi {F : SpinConfiguration N → ℝ} (hF : Continuous F) : Integrable F ν.toMeasure :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have h1 (x : Site) : ∫ σ, X σ * f x σ ∂ν.toMeasure = G x := by
    have e1 : (fun σ => X σ * f x σ) =
        fun σ => X σ * A x (σ x) - X σ * ∫ τ, A x (τ x) ∂ν.toMeasure :=
      funext fun σ => mul_sub _ _ _
    have e2 : ∫ σ, (X σ * A x (σ x) - X σ * ∫ τ, A x (τ x) ∂ν.toMeasure) ∂ν.toMeasure =
        ∫ σ, X σ * A x (σ x) ∂ν.toMeasure - ∫ σ, X σ * ∫ τ, A x (τ x) ∂ν.toMeasure ∂ν.toMeasure :=
      integral_sub (hi (X.continuous.mul (cA x))) ((hi X.continuous).mul_const _)
    rw [e1, e2, integral_mul_const, hX, zero_mul, sub_zero,
      integral_mul_site hν.gibbs x X (A x).continuous]
    exact integral_congr_ae (Filter.Eventually.of_forall fun s => (sq _).symm)
  have hsym (x y : Site) : 375 * contactWeight (x - y) = 375 * contactWeight (y - x) := by
    rw [contactWeight, contactWeight, norm_sub_rev]
  have h2 := bessel_le (μ := ν.toMeasure) (s := box n) (Φ := X) (f := f)
    (w := fun x y => 375 * contactWeight (x - y)) (m := fun x => √(level ν (A x) x))
    (Λ := 375 * (26 * (2 * n + 1) ^ 2)) (hm X.continuous)
    (fun x _ => hm ((cA x).sub continuous_const))
    (fun x _ y _ => mul_nonneg (by norm_num) (contactWeight_nonneg _)) hsym
    (fun x hx => by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (contactWeight_row hx) (by norm_num))
    (fun x _ y _ => by
      have h := abs_site_covariance_le hβ hν (A x) (A y) x y
      rw [Real.sqrt_mul (level_nonneg ν (A x) x)] at h
      exact h)
  simp only [h1, Real.sq_sqrt (level_nonneg ν _ _)] at h2
  have hG (x : Site) : 0 ≤ G x := integral_nonneg fun _ => sq_nonneg _
  have h3 : ∑ x ∈ box n, level ν (A x) x ≤ c * ∑ x ∈ box n, G x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => level_le hν.gibbs (A x) x
  change ∑ x ∈ box n, G x ≤ 9750 * c * (2 * n + 1) ^ 2 * V
  rcases (Finset.sum_nonneg fun x _ => hG x : 0 ≤ ∑ x ∈ box n, G x).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · refine le_of_mul_le_mul_right ?_ h0
    calc (∑ x ∈ box n, G x) * ∑ x ∈ box n, G x = (∑ x ∈ box n, G x) ^ 2 := (sq _).symm
      _ ≤ V * (375 * (26 * (2 * n + 1) ^ 2) * (c * ∑ x ∈ box n, G x)) :=
        h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) hV)
      _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple
end
