module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Tight
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Weak
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Rigidity
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Random positive paths with uniform fourth moments of a bound, a Lipschitz
constant and an inverse lower bound on compact intervals. The weighted
functional of the orbit invariance is continuous, and an orbit law fixes the
product of the values at two opposite times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction


/-- The weighted functional of the invariance is continuous, also where the
path vanishes at the new origin. -/
theorem continuous_weighted (s : ℝ) (Ψ : Path →ᵇ ℝ) :
    Continuous fun q : Path => q s ^ 2 * Ψ (rebase s q) := by
  have hs : Continuous fun q : Path => q s := by fun_prop
  refine continuous_iff_continuousAt.mpr fun q₀ => ?_
  rcases eq_or_ne (q₀ s) 0 with h | h
  · have h1 : Tendsto (fun q : Path => q s ^ 2 * ‖Ψ‖) (𝓝 q₀) (𝓝 0) := by
      have := ((hs.pow 2).mul_const ‖Ψ‖).tendsto q₀
      simpa [h] using this
    change Tendsto _ _ (𝓝 (q₀ s ^ 2 * Ψ (rebase s q₀)))
    rw [h, zero_pow two_ne_zero, zero_mul]
    refine squeeze_zero_norm (fun q => ?_) h1
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (Ψ.norm_coe_le_norm _) (sq_nonneg _)
  · have hr : ContinuousAt (rebase s) q₀ := by
      have h1 : rebase s = fun q : Path => q.comp ⟨fun t => s + t, by fun_prop⟩ *
          ContinuousMap.const ℝ (q s)⁻¹ := by
        funext q
        ext t
        exact div_eq_mul_inv _ _
      rw [h1]
      refine (ContinuousMap.continuous_precomp _).continuousAt.mul ?_
      exact ContinuousMap.continuous_const'.continuousAt.comp (hs.continuousAt.inv₀ h)
    exact (hs.pow 2).continuousAt.mul (Ψ.continuous.continuousAt.comp hr)

/-- The rigid form of an orbit law, read at two opposite times. -/
theorem IsOrbitLaw.pair {a : ℝ} {P : Measure Path} [IsProbabilityMeasure P] (h : IsOrbitLaw a P)
    (ha : 0 ≤ a) (s : ℝ) : ∀ᵐ q ∂P, q s * q (-s) = Real.exp (-(2 * a * s ^ 2)) := by
  rcases ha.eq_or_lt with rfl | ha
  · have h1 (s : ℝ) : ∀ᵐ q ∂P, q s = 1 := by
      have hs := h.integrable_sq s
      have hi : Integrable (fun q : Path => q s) P :=
        integrable_of_sq (by fun_prop) hs
      have h2 : ∫ q, (q s - 1) ^ 2 ∂P = 0 := by
        have h3 := h.invariant s 1
        simp only [FunLike.coe_one, Pi.one_apply, mul_one, integral_const, probReal_univ,
          smul_eq_mul] at h3
        have h4 := h.mean s
        simp only [zero_mul, neg_zero, zero_div, Real.exp_zero] at h4
        have h5 : ∀ q : Path, (q s - 1) ^ 2 = q s ^ 2 - 2 * q s + 1 := fun q => by ring
        simp only [h5]
        have h6 : Integrable (fun q : Path => q s ^ 2 - 2 * q s) P := hs.sub (hi.const_mul 2)
        rw [integral_add h6 (integrable_const _), integral_sub hs (hi.const_mul 2), integral_const_mul, h3, h4]
        simp
        norm_num
      have hi2 : Integrable (fun q : Path => (q s - 1) ^ 2) P := by
        refine ((hs.sub (hi.const_mul 2)).add (integrable_const 1)).congr (ae_of_all _ fun q => ?_)
        change q s ^ 2 - 2 * q s + 1 = _
        ring
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun q => sq_nonneg _) hi2).mp h2] with q hq
      exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hq)
    filter_upwards [h1 s, h1 (-s)] with q h2 h3
    rw [h2, h3]
    simp
  · filter_upwards [h.rigid ha] with q ⟨L, hL⟩
    rw [hL, hL, ← Real.exp_add]
    congr 1
    ring

variable {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- Uniform fourth moments of a bound, a Lipschitz constant and an inverse
lower bound on every compact interval. -/
structure IsControlled (ν : Measure Ω) (Q : ι → Ω → Path) (Θ : ι → ℕ → Ω → ℝ) (B : ℕ → ℝ) :
    Prop where
  measurable : ∀ i, Measurable (Q i)
  start : ∀ i ω, Q i ω 0 = 1
  measurable_bound : ∀ i j, Measurable (Θ i j)
  integrable : ∀ i j, Integrable (fun ω => Θ i j ω ^ 4) ν
  fourth : ∀ i j, ∫ ω, Θ i j ω ^ 4 ∂ν ≤ B j
  one_le : ∀ i j ω, 1 ≤ Θ i j ω
  upper : ∀ i (j : ℕ) ω, ∀ t : ℝ, |t| ≤ j → |Q i ω t| ≤ Θ i j ω
  lipschitz : ∀ i (j : ℕ) ω, ∀ s t : ℝ, |s| ≤ j → |t| ≤ j →
    |Q i ω s - Q i ω t| ≤ Θ i j ω * |s - t|
  lower : ∀ i (j : ℕ) ω, ∀ t : ℝ, |t| ≤ j → 1 ≤ Θ i j ω * Q i ω t

variable {Q : ι → Ω → Path} {Θ : ι → ℕ → Ω → ℝ} {B : ℕ → ℝ}

omit [IsProbabilityMeasure ν] in
theorem IsControlled.pos (h : IsControlled ν Q Θ B) (i : ι) (ω : Ω) (t : ℝ) : 0 < Q i ω t := by
  have h1 := h.lower i ⌈|t|⌉₊ ω t (Nat.le_ceil _)
  have h2 := h.one_le i ⌈|t|⌉₊ ω
  exact pos_of_mul_pos_right (one_pos.trans_le h1) (zero_le_one.trans h2)

theorem IsControlled.integral_law (h : IsControlled ν Q Θ B) (i : ι) {F : Path → ℝ}
    (hF : Continuous F) :
    ∫ q, F q ∂(pathLaw ν (h.measurable i)).toMeasure = ∫ ω, F (Q i ω) ∂ν :=
  integral_map (h.measurable i).aemeasurable hF.aestronglyMeasurable

omit [IsProbabilityMeasure ν] in
theorem IsControlled.first (h : IsControlled ν Q Θ B) (i : ι) (j : ℕ) :
    Integrable (Θ i j) ν ∧ ∫ ω, Θ i j ω ∂ν ≤ B j := by
  have hle (ω : Ω) : Θ i j ω ≤ Θ i j ω ^ 4 := le_self_pow₀ (h.one_le i j ω) (by norm_num)
  have hi : Integrable (Θ i j) ν := (h.integrable i j).mono'
    (h.measurable_bound i j).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (zero_le_one.trans (h.one_le i j ω))]
      exact hle ω)
  exact ⟨hi, (integral_mono hi (h.integrable i j) hle).trans (h.fourth i j)⟩

/-- A continuous functional of quadratic growth has uniform second moments. -/
theorem IsControlled.second (h : IsControlled ν Q Θ B) {F : Path → ℝ} (hF : Continuous F) {C : ℝ}
    (j : ℕ) (hb : ∀ i ω, F (Q i ω) ^ 2 ≤ C * Θ i j ω ^ 4) (hC : 0 ≤ C) (i : ι) :
    Integrable (fun q => F q ^ 2) (pathLaw ν (h.measurable i)).toMeasure ∧
      ∫ q, F q ^ 2 ∂(pathLaw ν (h.measurable i)).toMeasure ≤ C * B j := by
  have h1 : Integrable (fun ω => F (Q i ω) ^ 2) ν := by
    refine ((h.integrable i j).const_mul C).mono'
      ((hF.pow 2).measurable.comp (h.measurable i)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb i ω
  refine ⟨(integrable_map_measure (hF.pow 2).aestronglyMeasurable
    (h.measurable i).aemeasurable).mpr h1, ?_⟩
  rw [h.integral_law i (F := fun q => F q ^ 2) (hF.pow 2)]
  refine (integral_mono h1 ((h.integrable i j).const_mul C) (hb i)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h.fourth i j) hC

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
