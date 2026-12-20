module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.OverlapError
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.RecordDifference
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Projected record overlap in longitudinal-zero/sparse.md, lines 62–72.
The cutoff controls the coarse exponential only where both weights are nonzero.
The other two factors correspond to the intermediate and residual projections. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open scoped InnerProductSpace

private theorem weighted_error {s b c d ε G M U V : ℝ}
    (hs : 0 ≤ s) (hε : 0 ≤ ε) (hM : 0 < M) (hU : |U| ≤ M) (hV : |V| ≤ M)
    (hb : U ≠ 0 → V ≠ 0 → b ≤ M^2)
    (hg : |G| ≤ Real.exp (s * (b+c)) * |Real.exp (s*d) - 1| +
      ε * Real.exp (s * (b+c)) * (Real.exp (s*d) + 3)) :
    |U * V * G| ≤ M^2 * Real.exp (s*M^2) *
      (Real.exp (s*c) * |Real.exp (s*d) - 1| + ε * Real.exp (s*c) * (Real.exp (s*d) + 3)) := by
  have hw : |U * V| * Real.exp (s*b) ≤ M^2 * Real.exp (s*M^2) := by
    by_cases hu : U = 0
    · rw [hu, zero_mul, abs_zero, zero_mul]
      positivity
    by_cases hv : V = 0
    · rw [hv, mul_zero, abs_zero, zero_mul]
      positivity
    rw [abs_mul, sq M]
    exact mul_le_mul (mul_le_mul hU hV (abs_nonneg _) hM.le)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((hb hu hv).trans_eq (sq M)) hs))
      (Real.exp_pos _).le (mul_self_nonneg _)
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left hg (abs_nonneg _)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hw (by positivity))
  rw [mul_add s, Real.exp_add]
  ring

variable {I : Type*} [Fintype I] [DecidableEq I]
  {P₀ P : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I} {u v : EuclideanSpace ℝ I}
  {a R t M U V : ℝ}

theorem abs_projected_overlap_le (h₀ : IsProjection P₀) (hP : IsProjection P)
    (hn : ∀ x, P (P₀ x) = P₀ x) (ha : a ∈ Set.Ioo 0 1) (hR : 0 < R)
    (hc : (Fintype.card I : ℝ) ≤ R^3) (hlarge : 2 * intensity t a ≤ R^2)
    (hu : ∀ i, |u i| ≤ R⁻¹) (hv : ∀ i, |v i| ≤ R⁻¹)
    (hu' : ∀ i, |P u i| ≤ R⁻¹) (hv' : ∀ i, |P v i| ≤ R⁻¹)
    (hM : 0 < M) (hU : |U| ≤ M) (hV : |V| ≤ M)
    (hU₀ : U ≠ 0 → ‖P₀ u‖ ≤ M) (hV₀ : V ≠ 0 → ‖P₀ v‖ ≤ M) :
    |U * V * (∑ ω, recordWeight (t^2 / R^2) (fun _ => a) ω *
      (density a R u ω - density a R (P u) ω) * (density a R v ω - density a R (P v) ω))| ≤
      M^2 * Real.exp (intensity t a * M^2) *
        (Real.exp (intensity t a * ⟪(P - P₀) u, (P - P₀) v⟫_ℝ) *
            |Real.exp (intensity t a * ⟪(1 - P) u, (1 - P) v⟫_ℝ) - 1| +
          2 * (intensity t a)^2 / R * Real.exp (intensity t a * ⟪(P - P₀) u, (P - P₀) v⟫_ℝ) *
            (Real.exp (intensity t a * ⟪(1 - P) u, (1 - P) v⟫_ℝ) + 3)) := by
  have hsum (x y : EuclideanSpace ℝ I) : (∑ i, x i * y i) = ⟪x, y⟫_ℝ := by
    simp only [PiLp.inner_apply, Real.inner_apply]
  have he := abs_sum_density_difference_le (d := ⟪(1 - P) u, (1 - P) v⟫_ℝ)
    ha hR hc hlarge hu hv hu' hv'
    (by rw [hsum, hsum, hP.inner_right])
    (by rw [hsum, hsum, ← hP.inner_left])
    (by rw [hsum, hsum, hP.inner_split u v])
  rw [hsum, hP.inner_split_sub h₀ hn] at he
  refine weighted_error (intensity_nonneg ha _) (by positivity) hM hU hV ?_ he
  intro hU' hV'
  rw [sq]
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul (hU₀ hU') (hV₀ hV') (norm_nonneg _) hM.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
