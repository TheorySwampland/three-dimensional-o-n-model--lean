module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Band.Pair
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Band.Resolvent
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Band.Field

/-! Combining the homogeneous-field and gradient estimates in `centerstep/band.md`.
Given a linear source `v`, write it as `m u + Δu` with `u = (m + Δ)⁻¹v`.
The first part uses the chessboard estimate and the second the infrared bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Band

open Filter MeasureTheory PhaseDiagram Infrared StatMech.FrontierA
open scoped InnerProductSpace

variable {N : ℕ+} {k : ℕ} {F : Spin N → ℝ} {β A C τ : ℝ}

/-- Vector of all the site readings. -/
def reading (F : Spin N → ℝ) (σ : DyadicTorus k → Spin N) : Space k :=
  WithLp.toLp 2 (fun x => F (σ x))

theorem continuous_reading (hF : Continuous F) : Continuous (reading (k := k) F) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun x => hF.comp (continuous_apply x))

private theorem half_sum (μ : Measure (DyadicTorus k → Spin N)) [IsFiniteMeasure μ]
    (hF : Continuous F) (v : Space k) (w z : DyadicTorus k → ℝ)
    (h : ∀ x, v x = (1 / 2 : ℝ) * w x + (1 / 2 : ℝ) * z x) {P : ℝ}
    (hw : (∫ σ, Real.exp (∑ x, w x * F (σ x)) ∂μ) ≤ P)
    (hz : (∫ σ, Real.exp (∑ x, z x * F (σ x)) ∂μ) ≤ P) :
    (∫ σ, Real.exp ⟪v, reading F σ⟫_ℝ ∂μ) ≤ P := by
  let G (q : DyadicTorus k → ℝ) (σ : DyadicTorus k → Spin N) := ∑ x, q x * F (σ x)
  have hi (q) : Integrable (fun σ => 1/2 * Real.exp (G q σ)) μ :=
    ((((continuous_finsetSum _ fun x _ =>
      (hF.comp (continuous_apply x)).const_mul (q x)).rexp).const_mul _).integrable_of_hasCompactSupport
      (.of_compactSpace _))
  refine (integral_mono_of_nonneg (.of_forall fun _ => (Real.exp_pos _).le)
    ((hi w).add (hi z)) (.of_forall fun σ => ?_)).trans ?_
  · have he : ⟪v, reading F σ⟫_ℝ = (1/2 : ℝ) • G w σ + (1/2 : ℝ) • G z σ := by
      simp only [PiLp.inner_apply, Real.inner_apply, reading, h, G, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    dsimp only
    rw [he]
    exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (by norm_num) (by norm_num) (by norm_num)
  · simp only [Pi.add_apply]
    rw [integral_add (hi w) (hi z), integral_const_mul, integral_const_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ) ≤ 1/2))
      (mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 1/2))).trans_eq (by ring)

private theorem mass_part (hm : 0 < τ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (u : Space k) :
    A * (τ ^ r * Fintype.card (DyadicTorus k) +
      (∑ x, (2 * τ ^ (2-r) * u x) ^ 2) / τ ^ (2-r)) ≤
    A * (τ ^ r * Fintype.card (DyadicTorus k)) +
      (4*A + 2*C) * ⟪massive (τ ^ (2-r)) u, u⟫_ℝ := by
  let m := τ ^ (2-r)
  have hp : 0 < m := by unfold m; positivity
  have he : (∑ x, (2 * m * u x) ^ 2) / m = 4 * (m * ‖u‖ ^ 2) := by
    simp only [mul_pow, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  rw [he, mul_add, ← mul_assoc A 4, mul_comm A 4]
  exact add_le_add_right (mul_le_mul (le_add_of_nonneg_right (by positivity)) (energy_lower m u)
    (by positivity) (by positivity)) _

private theorem gradient_part (hm : 0 < τ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (u : Space k) :
    C * isingTorusDirichlet ((2 : ℝ) • u.ofLp) / 2 ≤
    A * (τ ^ r * Fintype.card (DyadicTorus k)) +
      (4*A + 2*C) * ⟪massive (τ ^ (2-r)) u, u⟫_ℝ := by
  rw [isingTorusDirichlet_smul, energy_massive]
  have hd : 0 ≤ isingTorusDirichlet u.ofLp :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  apply le_add_of_nonneg_of_le (by positivity)
  rw [show C * (2 ^ 2 * isingTorusDirichlet u.ofLp) / 2 =
    2 * C * isingTorusDirichlet u.ofLp by ring]
  exact mul_le_mul (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_left (by positivity))
    hd (by positivity)

/-- Combining the two costs gives one quadratic majorant with a soft cutoff. -/
theorem source_cost (hβ : 0 ≤ β) (hF : Continuous F) (hg : PolynomialField.Dominated β F)
    {D : ℝ} (hD : 0 < D) (hp : Homogeneous β F D) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ τ : ℝ, 0 < τ → ∀ᶠ k in atTop,
      ∀ S : Space k →ₗ[ℝ] Space k, (∀ v, massive (τ ^ (2-r)) (S v) = v) →
        LinearCost (torusLaw N β (dyadicProjection k)).toMeasure (reading F) S
          (A * (τ ^ r * Fintype.card (DyadicTorus k))) B := by
  obtain ⟨C, hC, hc⟩ := hg
  obtain ⟨A, hA, ha⟩ := quadratic_field hβ hF hD hp
  refine ⟨A, 4*A + 2*C, hA, by positivity, fun τ hτ => ?_⟩
  filter_upwards [ha τ hτ] with k hk S hs v
  let u := S v
  have hu : massive (τ ^ (2-r)) u = v := hs v
  refine half_sum _ hF v (fun x => 2 * τ ^ (2-r) * u x)
    (torusLaplace ((2 : ℝ) • u.ofLp)) (fun x => ?_) ?_ ?_
  · have he : torusLaplace ((2 : ℝ) • u.ofLp) x = 2 * torusLaplace u.ofLp x := by
      simp only [torusLaplace, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_add, mul_sub]
    rw [he, ← hu]
    change τ ^ (2-r) * u x + torusLaplace u.ofLp x = _
    ring
  · have h := mass_part hτ hA.le hC u
    rw [hu] at h
    exact (hk _).trans (Real.exp_le_exp.mpr h)
  · have h := gradient_part hτ hA.le hC u
    rw [hu] at h
    exact (hc _).trans (Real.exp_le_exp.mpr h)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Band
end
