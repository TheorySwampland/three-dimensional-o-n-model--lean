module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Kernel
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Uniform approximation of a smooth function on a compact set by polynomials,
together with its first and second derivatives, as used in
uniform-phase-diagram/center/sign.md, line 95. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign

open Filter MeasureTheory MvPolynomial Metric Set
open scoped Topology ContDiff

variable {κ : Type*} [Fintype κ]

/-- Polynomials which act like approximate identities on functions supported in
a fixed ball. -/
theorem exists_kernel (κ : Type*) [Fintype κ] {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ p : ℕ → MvPolynomial κ ℝ,
      ∀ g : EuclideanSpace ℝ κ → ℝ, Continuous g → HasCompactSupport g → (∀ x, ρ < ‖x‖ → g x = 0) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, ‖x‖ ≤ ρ → |blend (value (p n)) g x - g x| ≤ ε := by
  let B : Set (EuclideanSpace ℝ κ) := closedBall 0 (2 * ρ)
  let q : MvPolynomial κ ℝ := 1 - C ((2 * ρ) ^ 2)⁻¹ * ∑ k, X k ^ 2
  have hq (t : EuclideanSpace ℝ κ) : value q t = 1 - ((2 * ρ) ^ 2)⁻¹ * ‖t‖ ^ 2 := by
    simp [value, q, EuclideanSpace.real_norm_sq_eq]
  have hB : IsCompact B := isCompact_closedBall _ _
  have hr : (0:ℝ) < (2 * ρ) ^ 2 := by positivity
  have hmem {t : EuclideanSpace ℝ κ} : t ∈ B ↔ ‖t‖ ≤ 2 * ρ := by simp [B]
  have hq0 : value q 0 = 1 := by rw [hq]; simp
  have hqn (t : EuclideanSpace ℝ κ) (ht : t ∈ B) : 0 ≤ value q t := by
    rw [hq, sub_nonneg, inv_mul_le_iff₀ hr, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) (hmem.mp ht) 2
  have hql (t : EuclideanSpace ℝ κ) (_ : t ∈ B) (h : t ≠ 0) : value q t < value q 0 := by
    rw [hq0, hq]
    have : 0 < ‖t‖ := norm_pos_iff.mpr h
    exact sub_lt_self _ (by positivity)
  have hin : (0 : EuclideanSpace ℝ κ) ∈ closure (interior B) :=
    subset_closure (ball_subset_interior_closedBall (mem_ball_self (by positivity)))
  let z (n : ℕ) : ℝ := ∫ t in B, value q t ^ n
  have peak (g : EuclideanSpace ℝ κ → ℝ) (hg : Continuous g) :
      Tendsto (fun n : ℕ => (z n)⁻¹ • ∫ t in B, value q t ^ n • g t) atTop (𝓝 (g 0)) :=
    tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn hB
      (continuous_value q).continuousOn hql hqn (by rw [hq0]; exact one_pos) hin hg.continuousOn
  refine ⟨fun n => C (z n)⁻¹ * q ^ n, fun g hg hc hs ε hε => ?_⟩
  have hv (n : ℕ) (t : EuclideanSpace ℝ κ) : value (C (z n)⁻¹ * q ^ n) t =
      (z n)⁻¹ * value q t ^ n := by simp [value]
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp (hc.uniformContinuous_of_continuous hg)
    (ε / 2) (half_pos hε)
  let L : ℝ := 2 * M / δ ^ 2
  have hL : 0 ≤ L := by positivity
  have hmod (x t : EuclideanSpace ℝ κ) : |g (x - t) - g x| ≤ ε / 2 + L * ‖t‖ ^ 2 := by
    rcases lt_or_ge ‖t‖ δ with h | h
    · have h1 := hu (a := x - t) (b := x) (by rw [dist_eq_norm]; simpa using h)
      rw [Real.dist_eq] at h1
      have : 0 ≤ L * ‖t‖ ^ 2 := by positivity
      linarith only [h1, this]
    · have h1 : |g (x - t) - g x| ≤ 2 * M := by
        refine (abs_sub _ _).trans ?_
        have h2 := hM (x - t)
        have h3 := hM x
        rw [Real.norm_eq_abs] at h2 h3
        linarith only [h2, h3]
      have h2 : 2 * M ≤ L * ‖t‖ ^ 2 := by
        have h3 : δ ^ 2 ≤ ‖t‖ ^ 2 := pow_le_pow_left₀ hδ.le h 2
        have h4 : L * δ ^ 2 = 2 * M := by
          unfold L
          field_simp
        rw [← h4]
        exact mul_le_mul_of_nonneg_left h3 hL
      linarith only [h1, h2, hε]
  have e1 := peak (fun _ => 1) continuous_const
  have e2 := peak (fun t => L * ‖t‖ ^ 2) (by fun_prop)
  have e3 : ∀ᶠ n in atTop, (z n)⁻¹ • ∫ t in B, value q t ^ n • (1:ℝ) > 1 / 2 :=
    e1.eventually_const_lt (by norm_num)
  have e4 : ∀ᶠ n in atTop, (z n)⁻¹ • ∫ t in B, value q t ^ n • (L * ‖t‖ ^ 2) < ε / 2 :=
    e2.eventually_lt_const (by simpa using half_pos hε)
  filter_upwards [e3, e4] with n h3 h4 x hx
  have hz0 : 0 ≤ z n := setIntegral_nonneg hB.measurableSet fun t ht => pow_nonneg (hqn t ht) n
  have hz : z n ≠ 0 := by
    intro h
    rw [h, inv_zero, zero_smul] at h3
    exact absurd h3 (by norm_num)
  have hio {f : EuclideanSpace ℝ κ → ℝ} (hf : Continuous f) : IntegrableOn f B :=
    hf.continuousOn.integrableOn_compact hB
  have cq : Continuous fun t => value q t ^ n := (continuous_value q).pow n
  have cg : Continuous fun t => g (x - t) := hg.comp (continuous_const.sub continuous_id)
  have h5 : blend (value (C (z n)⁻¹ * q ^ n)) g x =
      (z n)⁻¹ * ∫ t in B, value q t ^ n * g (x - t) := by
    rw [blend_eq, ← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B)]
    · exact setIntegral_congr_fun hB.measurableSet fun t _ => by simp only [hv, mul_assoc]
    · intro t ht
      rw [hs, mul_zero]
      have h6 : 2 * ρ < ‖t‖ := not_le.mp fun h => ht (hmem.mpr h)
      have h7 := norm_sub_norm_le t x
      rw [norm_sub_rev] at h7
      linarith only [h6, h7, hx]
  have h6 : g x = (z n)⁻¹ * ∫ t in B, value q t ^ n * g x := by
    rw [integral_mul_const]
    change _ = (z n)⁻¹ * (z n * g x)
    rw [inv_mul_cancel_left₀ hz]
  have c1 : Continuous fun t => value q t ^ n * g (x - t) := cq.mul cg
  have c2 : Continuous fun t => value q t ^ n * g x := cq.mul continuous_const
  have h7 : blend (value (C (z n)⁻¹ * q ^ n)) g x - g x =
      (z n)⁻¹ * ∫ t in B, value q t ^ n * (g (x - t) - g x) := by
    conv_lhs => rw [h5, h6]
    rw [← mul_sub, ← integral_sub (hio c1) (hio c2)]
    simp only [mul_sub]
  rw [h7, abs_mul, abs_of_nonneg (inv_nonneg.mpr hz0)]
  have c3 : Continuous fun t => value q t ^ n * (g (x - t) - g x) := cq.mul (cg.sub continuous_const)
  have c4 : Continuous fun t => value q t ^ n * (ε / 2) := cq.mul continuous_const
  have c5 : Continuous fun t => value q t ^ n * (L * ‖t‖ ^ 2) := cq.mul (by fun_prop)
  have h8 : |∫ t in B, value q t ^ n * (g (x - t) - g x)| ≤
      ∫ t in B, (value q t ^ n * (ε / 2) + value q t ^ n * (L * ‖t‖ ^ 2)) := by
    refine (abs_integral_le_integral_abs).trans (setIntegral_mono_on (hio c3).abs
      ((hio c4).add (hio c5)) hB.measurableSet fun t ht => ?_)
    rw [abs_mul, abs_of_nonneg (pow_nonneg (hqn t ht) n), ← mul_add]
    exact mul_le_mul_of_nonneg_left (hmod x t) (pow_nonneg (hqn t ht) n)
  rw [integral_add (hio c4) (hio c5), integral_mul_const] at h8
  have h9 := mul_le_mul_of_nonneg_left h8 (inv_nonneg.mpr hz0)
  refine h9.trans ?_
  change (z n)⁻¹ * (z n * (ε / 2) + _) ≤ ε
  rw [mul_add, inv_mul_cancel_left₀ hz]
  simp only [smul_eq_mul] at h4
  linarith only [h4]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign
end
