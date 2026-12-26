module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Domination
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.SquareBound

/-! Soft frequency cutoff for `centerstep/band.md`. The inverse of `m + Δ` interpolates
between the chessboard quadratic cost `1 / m` and the inverse Laplacian cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Band

open PhaseDiagram Infrared StatMech.FrontierA
open scoped InnerProductSpace

abbrev Space (k : ℕ) := EuclideanSpace ℝ (DyadicTorus k)

variable {k : ℕ} {m : ℝ}

/-- The positive Laplacian with mass `m`. -/
def massive (m : ℝ) : Space k →ₗ[ℝ] Space k where
  toFun v := m • v + WithLp.toLp 2 (torusLaplace v.ofLp)
  map_add' v w := by
    have h : torusLaplace (v + w).ofLp = torusLaplace v.ofLp + torusLaplace w.ofLp := by
      funext x
      simp only [WithLp.ofLp_add, torusLaplace, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h, smul_add, WithLp.toLp_add]
    abel
  map_smul' c v := by
    have h : torusLaplace (c • v).ofLp = c • torusLaplace v.ofLp := by
      funext x
      simp only [WithLp.ofLp_smul, torusLaplace, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        mul_add, mul_sub]
    rw [h, WithLp.toLp_smul, RingHom.id_apply, smul_add, smul_comm m]

theorem pair_massive (m : ℝ) (v w : Space k) :
    ⟪massive m v, w⟫_ℝ = m * ⟪v, w⟫_ℝ + isingTorusDirichletBilinear v.ofLp w.ofLp := by
  change ⟪m • v + WithLp.toLp 2 (torusLaplace v.ofLp), w⟫_ℝ = _
  rw [inner_add_left, real_inner_smul_left, torus_dirichlet_laplace]
  simp only [PiLp.inner_apply, Real.inner_apply, torusLaplace, Finset.sum_mul]

theorem energy_massive (m : ℝ) (v : Space k) :
    ⟪massive m v, v⟫_ℝ = m * ‖v‖ ^ 2 + isingTorusDirichlet v.ofLp := by
  rw [pair_massive, real_inner_self_eq_norm_sq]
  rfl

theorem energy_lower (m : ℝ) (v : Space k) : m * ‖v‖ ^ 2 ≤ ⟪massive m v, v⟫_ℝ := by
  rw [energy_massive]
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem massive_symmetric (m : ℝ) : (massive (k := k) m).IsSymmetric := by
  intro v w
  rw [real_inner_comm (massive m w), pair_massive, pair_massive, real_inner_comm w,
    isingTorusDirichletBilinear_symm]

/-- The regularized Green operator, including the constant mode. -/
theorem exists_resolvent (hm : 0 < m) (k : ℕ) :
    ∃ S : Space k →ₗ[ℝ] Space k, S.IsSymmetric ∧ ∀ v, massive m (S v) = v := by
  have hi : Function.Injective (massive (k := k) m) := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun v hv => ?_)
    have h := energy_lower m v
    rw [hv, inner_zero_left] at h
    by_contra hn
    exact not_lt_of_ge h (mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr hn)))
  let E := LinearEquiv.ofInjectiveEndo _ hi
  have hs : E.toLinearMap.IsSymmetric := massive_symmetric m
  exact ⟨E.symm.toLinearMap, hs.toLinearMap_symm, E.apply_symm_apply⟩

theorem resolvent_bounds (hm : 0 < m) {S : Space k →ₗ[ℝ] Space k}
    (hs : ∀ v, massive m (S v) = v) (v : Space k) :
    0 ≤ ⟪v, S v⟫_ℝ ∧ ⟪v, S v⟫_ℝ ≤ m⁻¹ * ‖v‖ ^ 2 := by
  have h := energy_lower m (S v)
  rw [hs] at h
  refine ⟨le_trans (by positivity) h, (real_inner_le_norm _ _).trans ?_⟩
  rcases (norm_nonneg (S v)).eq_or_lt with hz | hz
  · rw [← hz, mul_zero]
    positivity
  have hl : m * ‖S v‖ ≤ ‖v‖ := by
    apply (mul_le_mul_iff_left₀ hz).mp
    rw [mul_assoc, ← sq]
    exact h.trans (real_inner_le_norm _ _)
  exact (mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hm).mpr hl) (norm_nonneg _)).trans_eq
    (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Band
end
