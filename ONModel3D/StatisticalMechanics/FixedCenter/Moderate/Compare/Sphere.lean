module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
public import ONModel3D.StatisticalMechanics.BondTransform
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Leaf
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.ExponentialBounds

/-! One-site integrals of zonal weights. At zero field and zero anisotropy the
conditional mean of a coordinate of a pendant is a fixed positive multiple of the same
coordinate of its lattice spin, research/critical-state/work/moderate.md, section 1,
item 6. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare

open LeeYang MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+}

theorem integral_rotate (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (F : Spin N → ℝ) :
    ∫ t, F (rotateSpin U t) ∂sphereLaw N = ∫ t, F t ∂sphereLaw N :=
  (rotateSpin_measurePreserving U).integral_comp (rotateSpin U).measurableEmbedding F

/-- The integral of a zonal reading does not depend on its axis. -/
theorem integral_zonal (φ : ℝ → ℝ) (x y : Spin N) :
    ∫ t : Spin N, φ ⟪x.val, t.val⟫_ℝ ∂sphereLaw N = ∫ t : Spin N, φ ⟪y.val, t.val⟫_ℝ ∂sphereLaw N := by
  let U := (ℝ ∙ (x.val - y.val))ᗮ.reflection
  have hu : U x.val = y.val :=
    Submodule.reflection_sub ((norm_eq_of_mem_sphere x).trans (norm_eq_of_mem_sphere y).symm)
  rw [← integral_rotate U fun t : Spin N => φ ⟪y.val, t.val⟫_ℝ]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  change φ ⟪x.val, t.val⟫_ℝ = φ ⟪y.val, U t.val⟫_ℝ
  rw [← hu, U.inner_map_map]

/-- The unit vector of the coordinate `k`. -/
def axisSpin (k : Fin N) : Spin N :=
  ⟨EuclideanSpace.single k 1, by simp⟩

theorem inner_axisSpin (k : Fin N) (t : Spin N) : ⟪(axisSpin k).val, t.val⟫_ℝ = t.val k := by
  simp [axisSpin, EuclideanSpace.inner_single_left]

theorem integral_axis (φ : ℝ → ℝ) (x : Spin N) (k : Fin N) :
    ∫ t : Spin N, φ ⟪x.val, t.val⟫_ℝ ∂sphereLaw N = ∫ t : Spin N, φ (t.val k) ∂sphereLaw N := by
  simpa only [inner_axisSpin] using integral_zonal φ x (axisSpin k)

theorem continuous_coordinate (k : Fin N) : Continuous fun t : Spin N => t.val k :=
  (EuclideanSpace.proj k).continuous.comp continuous_subtypeVal

theorem abs_coordinate_le (t : Spin N) (k : Fin N) : |t.val k| ≤ 1 :=
  (PiLp.norm_apply_le t.val k).trans_eq (norm_eq_of_mem_sphere t)

theorem integral_coordinate (k : Fin N) : ∫ t : Spin N, t.val k ∂sphereLaw N = 0 := by
  have h := integral_rotate (LinearIsometryEquiv.neg ℝ) fun t : Spin N => t.val k
  have he (t : Spin N) : (rotateSpin (LinearIsometryEquiv.neg ℝ) t).val k = -t.val k := rfl
  simp only [he, integral_neg] at h
  linarith only [h]

theorem integral_coordinate_sq (k : Fin N) :
    ∫ t : Spin N, t.val k ^ 2 ∂sphereLaw N = 1 / (N : ℕ) := by
  have h1 (l : Fin N) : ∫ t : Spin N, t.val l ^ 2 ∂sphereLaw N =
      ∫ t : Spin N, t.val k ^ 2 ∂sphereLaw N := by
    simpa only [inner_axisSpin] using integral_zonal (fun r => r ^ 2) (axisSpin l) (axisSpin k)
  have h2 : ∑ l, ∫ t : Spin N, t.val l ^ 2 ∂sphereLaw N = 1 := by
    rw [← integral_finsetSum (f := fun l (t : Spin N) => t.val l ^ 2) _ fun l _ =>
      sphere_integrable ((continuous_coordinate l).pow 2)]
    have h (t : Spin N) : ∑ l, t.val l ^ 2 = 1 := by
      have h := EuclideanSpace.real_norm_sq_eq t.val
      rwa [norm_eq_of_mem_sphere t, one_pow, eq_comm] at h
    simp only [h, integral_const, probReal_univ, one_smul]
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  rw [eq_div_iff (Nat.cast_ne_zero.mpr N.pos.ne'), mul_comm]
  exact h2

/-- The first coordinate, used to fix a direction. -/
def origin (N : ℕ+) : Fin N := ⟨0, N.pos⟩

/-- The response of a pendant to its lattice spin at zero field and zero anisotropy. -/
def response (N : ℕ+) : ℝ :=
  (∫ t : Spin N, t.val (origin N) * Real.exp (t.val (origin N)) ∂sphereLaw N) /
    ∫ t : Spin N, Real.exp (t.val (origin N)) ∂sphereLaw N

theorem response_pos (N : ℕ+) : 0 < response N := by
  let k := origin N
  have hk := continuous_coordinate k
  refine div_pos ?_ (integral_exp_pos (sphere_integrable hk.rexp))
  have h (t : Spin N) : t.val k + t.val k ^ 2 / 2 ≤ t.val k * Real.exp (t.val k) := by
    have h1 := abs_le.mp (abs_coordinate_le t k)
    rcases le_total 0 (t.val k) with h0 | h0
    · have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t.val k)) h0
      nlinarith only [h2, sq_nonneg (t.val k)]
    · have h3 : Real.exp (t.val k) ≤ 1 + t.val k / 2 := by
        have h4 := Real.add_one_le_exp (-t.val k)
        have h5 : Real.exp (t.val k) * Real.exp (-t.val k) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have h6 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (t.val k)).le
        have h7 : 0 < 1 - t.val k := by linarith only [h0]
        have h8 : Real.exp (t.val k) * (1 - t.val k) ≤ (1 + t.val k / 2) * (1 - t.val k) := by
          nlinarith only [h6, h5, h0, h1.1]
        exact le_of_mul_le_mul_right h8 h7
      nlinarith only [mul_le_mul_of_nonpos_left h3 h0]
  have h1 := integral_mono (sphere_integrable (hk.add ((hk.pow 2).div_const 2)))
    (sphere_integrable (hk.mul hk.rexp)) h
  refine lt_of_lt_of_le ?_ h1
  have h2 := integral_add (sphere_integrable hk) (sphere_integrable ((hk.pow 2).div_const 2))
  simp only [Pi.pow_apply, integral_div] at h2
  refine lt_of_lt_of_eq ?_ h2.symm
  rw [integral_coordinate, integral_coordinate_sq, zero_add]
  have := N.pos
  positivity

theorem pull_zero (a b : Fin N) (u t : Spin N) : pull a b 0 0 u t = ⟪u.val, t.val⟫_ℝ := by
  simp [pull]

/-- The conditional mean of a coordinate at zero field and zero anisotropy. -/
theorem leaf_zero (a b k : Fin N) (u : Spin N) :
    leaf a b 0 0 (fun t => t.val k) u = response N * u.val k := by
  have hi : Continuous fun t : Spin N => ⟪u.val, t.val⟫_ℝ :=
    continuous_const.inner (𝕜 := ℝ) continuous_subtypeVal
  have hk := continuous_coordinate k
  let U := (ℝ ∙ u.val).reflection
  have hu : U u.val = u.val :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self u.val)
  have he (t : Spin N) : (rotateSpin U t).val k *
      Real.exp ⟪u.val, (rotateSpin U t).val⟫_ℝ + t.val k * Real.exp ⟪u.val, t.val⟫_ℝ =
        (2 * u.val k) * (⟪u.val, t.val⟫_ℝ * Real.exp ⟪u.val, t.val⟫_ℝ) := by
    have h1 : ⟪u.val, (rotateSpin U t).val⟫_ℝ = ⟪u.val, t.val⟫_ℝ := by
      change ⟪u.val, U t.val⟫_ℝ = _
      nth_rw 1 [← hu]
      exact U.inner_map_map _ _
    have h2 : (rotateSpin U t).val k = 2 * (⟪u.val, t.val⟫_ℝ * u.val k) - t.val k := by
      change (U t.val) k = _
      rw [Submodule.reflection_singleton_apply, norm_eq_of_mem_sphere, RCLike.ofReal_one, one_pow,
        div_one, two_nsmul]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h1, h2]
    ring
  have h1 := integral_congr_ae (μ := sphereLaw N) (ae_of_all _ he)
  have hc : Continuous fun t : Spin N => t.val k * Real.exp ⟪u.val, t.val⟫_ℝ := hk.mul hi.rexp
  rw [integral_add (f := fun t => (rotateSpin U t).val k *
      Real.exp ⟪u.val, (rotateSpin U t).val⟫_ℝ) (g := fun t => t.val k * Real.exp ⟪u.val, t.val⟫_ℝ)
      (sphere_integrable (hc.comp (rotateSpin U).continuous)) (sphere_integrable hc),
    integral_rotate U fun t : Spin N => t.val k * Real.exp ⟪u.val, t.val⟫_ℝ,
    integral_const_mul] at h1
  simp only [leaf, pull_zero]
  rw [integral_axis (fun r => r * Real.exp r) u (origin N)] at h1
  rw [integral_axis Real.exp u (origin N), response, div_mul_eq_mul_div]
  refine congrArg (· / _) ?_
  linarith only [h1]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare
end
