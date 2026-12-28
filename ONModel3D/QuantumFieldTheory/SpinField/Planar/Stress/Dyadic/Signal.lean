module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal.Moment
import Mathlib.Analysis.SpecificLimits.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal.Box
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform square exponential moments of finite magnetic signals

The same explicit rate applies in the full free state and in every
zero-boundary free volume containing the signal. No lower cutoff on the
volume is needed. The coefficients may have either sign.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Signal

open Critical Critical.Interaction NonGaussian MeasureTheory Filter StatisticalMechanics

/-- A common positive rate even when the upper bound vanishes. -/
def rate (B : ℝ) : ℝ := (2 * (1 + |B|))⁻¹

theorem rate_pos (B : ℝ) : 0 < rate B := by
  unfold rate
  positivity

theorem rate_mul_le {V B : ℝ} (h : V ≤ B) : rate B * V ≤ 1 / 2 := by
  rw [rate, inv_mul_le_iff₀ (by positivity)]
  linarith [le_abs_self B]

/-- A factorial bound on the even moments sums to a geometric bound on
the square exponential. The result retains the chosen rate. -/
theorem integral_exp_sq_of_moment {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {X : Observable} (hX : Continuous X) {V t : ℝ} (hV : 0 ≤ V) (ht : 0 ≤ t) (hsmall : t * V < 1)
    (hm : ∀ m : ℕ, (∫ σ, (X σ) ^ (2*m) ∂μ.toMeasure) ≤ m.factorial * V^m) :
    (∫ σ, Real.exp (t * (X σ)^2) ∂μ.toMeasure) ≤ (1 - t * V)⁻¹ := by
  let u (m : ℕ) (σ : SpinConfiguration 2) := (t * (X σ)^2)^m / (m.factorial : ℝ)
  have hu (m : ℕ) : Continuous (u m) :=
    ((continuous_const.mul (hX.pow 2)).pow m).div_const _
  have hh (σ) : HasSum (fun m => u m σ) (Real.exp (t * (X σ)^2)) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [u, smul_eq_mul, inv_mul_eq_div] using
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t * (X σ)^2)
  have hs : HasSum (fun m => ∫ σ, u m σ ∂μ.toMeasure)
      (∫ σ, Real.exp (t * (X σ)^2) ∂μ.toMeasure) := by
    refine hasSum_integral_of_dominated_convergence u (fun m => (hu m).aestronglyMeasurable)
      (fun m => Eventually.of_forall fun σ => ?_) (Eventually.of_forall fun σ => (hh σ).summable)
      ?_ (Eventually.of_forall hh)
    · exact (Real.norm_of_nonneg (show 0 ≤ u m σ by unfold u; positivity)).le
    · have he (σ) := (hh σ).tsum_eq
      simp_rw [he]
      exact (continuous_const.mul (hX.pow 2)).rexp.integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have hg := hasSum_geometric_of_lt_one (mul_nonneg ht hV) hsmall
  rw [← hs.tsum_eq, ← hg.tsum_eq]
  refine hs.summable.tsum_le_tsum (fun m => ?_) hg.summable
  simp only [u, mul_pow, ← pow_mul, integral_div, integral_const_mul]
  rw [div_le_iff₀ (by positivity : 0 < (m.factorial : ℝ))]
  refine (mul_le_mul_of_nonneg_left (hm m) (pow_nonneg ht m)).trans_eq ?_
  ring

private theorem integral_exp_sq_bound {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {X : Observable} (hX : Continuous X) {V B : ℝ} (hV : 0 ≤ V) (hB : V ≤ B)
    (hm : ∀ m : ℕ, (∫ σ, (X σ) ^ (2*m) ∂μ.toMeasure) ≤ m.factorial * V^m) :
    (∫ σ, Real.exp (rate B * (X σ)^2) ∂μ.toMeasure) ≤ 2 := by
  have hr := rate_mul_le hB
  refine (integral_exp_sq_of_moment hX hV (rate_pos B).le (hr.trans_lt (by norm_num)) hm).trans ?_
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - rate B * V)]
  linarith

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s Λ : Finset Site}
  {w : Site → ℝ} {B : ℝ} {k : ℕ}

theorem integral_exp_sq (hν : IsFreeBoundaryState betaChi ν)
    (hB : variance ν s w ≤ B) (i : Fin 2) :
    (∫ σ, Real.exp (rate B * (field s w i σ)^2) ∂ν.toMeasure) ≤ 2 :=
  integral_exp_sq_bound (continuous_field _ _ _) (variance_nonneg hν _ _) hB (integral_even_le hν s w i)

theorem integral_exp_sq_volume (hν : IsFreeBoundaryState betaChi ν)
    (hB : variance ν s w ≤ B) (hs : s ⊆ Λ) (i : Fin 2) :
    (∫ σ, Real.exp (rate B * (field s w i σ)^2)
      ∂(volumeLaw betaChi Λ 0 (exterior 0)).toMeasure) ≤ 2 :=
  integral_exp_sq_bound (continuous_field _ _ _) (variance_nonneg hν _ _) hB
    (integral_even_volume_le hν hs w i)

theorem integral_exp_sq_freeCube (hν : IsFreeBoundaryState betaChi ν)
    (hB : variance ν s w ≤ B) (hs : s ⊆ box k) (i : Fin 2) :
    (∫ σ, Real.exp (rate B * (field s w i σ)^2) ∂(freeCube k).toMeasure) ≤ 2 :=
  integral_exp_sq_volume hν hB (hs.trans (Cut.box_subset (by omega : k ≤ 4 * k))) i

/-- A single choice of constants works on the full lattice and on all
free cubes that contain a fixed translate of a normalized window. -/
theorem integral_exp_sq_of_box (hν : IsFreeBoundaryState betaChi ν)
    {ℓ K : ℝ} {x₀ : Site} (hℓ : 1 ≤ ℓ) (hK : 0 ≤ K)
    (hs : ∀ x ∈ s, x - x₀ ∈ box ⌊ℓ⌋₊)
    (hw : ∀ x ∈ s, |w x| ≤ K * (Real.sqrt (ℓ ^ 3 * boxSum ν (2 * ⌊ℓ⌋₊)))⁻¹) (i : Fin 2) :
    (∫ σ, Real.exp (rate (27*K^2) * (field s w i σ)^2) ∂ν.toMeasure) ≤ 2 ∧
      ∀ k, s ⊆ box k →
        (∫ σ, Real.exp (rate (27*K^2) * (field s w i σ)^2) ∂(freeCube k).toMeasure) ≤ 2 := by
  have hB := variance_le_of_box hν hℓ hK hs hw
  exact ⟨integral_exp_sq hν hB i, fun _ h => integral_exp_sq_freeCube hν hB h i⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Signal
end
