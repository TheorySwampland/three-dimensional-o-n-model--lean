module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Posterior
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Block
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! One-site readings of a lattice law whose edge differences are dominated by a Gaussian and
whose spatial mean has a small variance. The block averages are close to the mean, see
research/critical-state/work/moderate.md, section 三, item 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge
open Domination (block cell exists_block_table exists_full_table block_full card_cube)
section Gaussian

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {G : Ω → ℝ} {C : ℝ}

theorem mean_zero_of_exp (hG : Continuous G) (hC : 0 < C)
    (h : ∀ z : ℝ, ∫ ω, Real.exp (z * G ω) ∂μ ≤ Real.exp (C * z ^ 2)) : ∫ ω, G ω ∂μ = 0 := by
  set m := ∫ ω, G ω ∂μ with hm
  have h1 := convexOn_exp.map_integral_le (μ := μ) (f := fun ω => m / (2 * C) * G ω)
    Real.continuous_exp.continuousOn isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _)
    (integrable_continuous (hG.const_mul _)) (integrable_continuous (hG.const_mul _).rexp)
  rw [integral_const_mul, ← hm] at h1
  have h2 := Real.exp_le_exp.mp (h1.trans (h (m / (2 * C))))
  have h3 : m / (2 * C) * m = 2 * (m ^ 2 / (4 * C)) := by
    field_simp
    ring
  have h4 : C * (m / (2 * C)) ^ 2 = m ^ 2 / (4 * C) := by
    field_simp
    ring
  rw [h3, h4] at h2
  have h5 : m ^ 2 / (4 * C) ≤ 0 := by linarith
  have h6 : m ^ 2 ≤ 0 := by
    rw [div_le_iff₀ (by positivity), zero_mul] at h5
    exact h5
  exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h6 (sq_nonneg m))

theorem two_add_sq_le (y : ℝ) : 2 + y ^ 2 / 2 ≤ Real.exp y + Real.exp (-y) := by
  rcases le_total 0 y with h | h
  · linarith [Real.quadratic_le_exp_of_nonneg h, Real.add_one_le_exp (-y)]
  · have h1 := Real.quadratic_le_exp_of_nonneg (neg_nonneg.mpr h)
    rw [neg_sq] at h1
    linarith [Real.add_one_le_exp y]

theorem second_moment_le (hG : Continuous G) (hC : 0 < C)
    (h : ∀ z : ℝ, ∫ ω, Real.exp (z * G ω) ∂μ ≤ Real.exp (C * z ^ 2)) :
    ∫ ω, G ω ^ 2 ∂μ ≤ 8 * C := by
  have hi (z : ℝ) : Integrable (fun ω => Real.exp (z * G ω)) μ :=
    integrable_continuous (hG.const_mul z).rexp
  set z := (√C)⁻¹ with hz
  have hz2 : z ^ 2 = C⁻¹ := by rw [hz, inv_pow, Real.sq_sqrt hC.le]
  have h1 : ∫ ω, (2 + z ^ 2 / 2 * G ω ^ 2) ∂μ ≤
      ∫ ω, (Real.exp (z * G ω) + Real.exp (-z * G ω)) ∂μ := by
    refine integral_mono (integrable_continuous (continuous_const.add ((hG.pow 2).const_mul _)))
      ((hi z).add (hi (-z))) fun ω => ?_
    have h2 := two_add_sq_le (z * G ω)
    rw [← neg_mul, mul_pow] at h2
    linarith
  have h8 : Integrable (fun ω => z ^ 2 / 2 * G ω ^ 2) μ :=
    integrable_continuous ((hG.pow 2).const_mul _)
  rw [integral_add (integrable_const _) h8,
    integral_add (hi z) (hi (-z)), integral_const_mul, integral_const, probReal_univ, one_smul] at h1
  have h3 := h z
  have h4 := h (-z)
  rw [neg_sq] at h4
  rw [hz2, mul_inv_cancel₀ hC.ne'] at h3 h4
  have h5 : C⁻¹ / 2 * ∫ ω, G ω ^ 2 ∂μ ≤ 4 := by
    rw [hz2] at h1
    linarith [Real.exp_one_lt_d9]
  have h6 := mul_le_mul_of_nonneg_left h5 (mul_pos two_pos hC).le
  have h7 : 2 * C * (C⁻¹ / 2 * ∫ ω, G ω ^ 2 ∂μ) = ∫ ω, G ω ^ 2 ∂μ := by
    field_simp
  linarith

end Gaussian

theorem add_sq_two_le (u v m : ℝ) :
    (u - m) ^ 2 ≤ 2 * (u - v) ^ 2 + 2 * (v - m) ^ 2 := by
  nlinarith [sq_nonneg (u - v - (v - m))]

variable {N : ℕ+} {k : ℕ} {μ : Measure (DyadicTorus k → Spin N)} [IsProbabilityMeasure μ]
  {A : Set (Spin N → ℝ)} {C r : ℝ}

/-- A lattice law with dominated edge differences and a small variance of spatial means,
for all one-site readings in `A`. -/
structure Regular (μ : Measure (DyadicTorus k → Spin N)) (A : Set (Spin N → ℝ))
    (C r : ℝ) : Prop where
  continuous : ∀ F ∈ A, Continuous F
  bound : ∀ F ∈ A, ∀ s, |F s| ≤ 3
  edge : ∀ F ∈ A, ∀ g : DyadicTorus k × Fin 3 → ℝ, ∫ ω, Real.exp (∑ e, g e *
    (F (ω e.1) - F (ω (Large.target (dyadicProjection k) e)))) ∂μ ≤ Real.exp (C * ∑ e, g e ^ 2)
  spatial : ∀ F ∈ A, ∫ ω, ((Fintype.card (DyadicTorus k) : ℝ)⁻¹ * ∑ y, F (ω y) -
    ∫ ω, (Fintype.card (DyadicTorus k) : ℝ)⁻¹ * ∑ y, F (ω y) ∂μ) ^ 2 ∂μ ≤ r

theorem continuous_site {F : Spin N → ℝ} (hF : Continuous F) (x : DyadicTorus k) :
    Continuous fun ω : DyadicTorus k → Spin N => F (ω x) := hF.comp (continuous_apply x)

theorem continuous_block {F : Spin N → ℝ} (hF : Continuous F) (R : ℕ) (x : DyadicTorus k) :
    Continuous fun ω : DyadicTorus k → Spin N => block R (fun y => F (ω y)) x :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ => continuous_site hF _)

theorem block_one (u : DyadicTorus k → ℝ) (x : DyadicTorus k) : block 1 u x = u x := by
  have h : x + cell k (fun _ => 0) = x := by
    funext i
    simp [cell]
  simp [block, h]

omit [IsProbabilityMeasure μ] in
/-- The difference between a site and its block, tested with a weight. -/
theorem Regular.high (hR : Regular μ A C r) (hC : 0 < C) {F : Spin N → ℝ} (hF : F ∈ A) {R : ℕ}
    (h0 : 0 < R) (w : DyadicTorus k → ℝ) :
    ∫ ω, Real.exp (∑ x, w x * (F (ω x) - block R (fun y => F (ω y)) x)) ∂μ ≤
      Real.exp (C * (9 * (R : ℝ) ^ 2) * ∑ x, w x ^ 2) := by
  obtain ⟨g, h1, h2⟩ := exists_block_table w h0
  simp only [h1 fun y => F (_ : Spin N)]
  refine (hR.edge F hF g).trans (Real.exp_le_exp.mpr ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 hC.le

omit [IsProbabilityMeasure μ] in
/-- The difference between a block and the whole torus. -/
theorem Regular.table (hR : Regular μ A C r) (hC : 0 < C) {F : Spin N → ℝ} (hF : F ∈ A) {i : ℕ}
    (hi : i ≤ k + 2) (x : DyadicTorus k) (z : ℝ) :
    ∫ ω, Real.exp (z * (block (2 ^ i) (fun y => F (ω y)) x -
      (Fintype.card (DyadicTorus k) : ℝ)⁻¹ * ∑ y, F (ω y))) ∂μ ≤
        Real.exp (C * (121 / (2:ℝ) ^ i) * z ^ 2) := by
  obtain ⟨g, h1, h2⟩ := exists_full_table x hi
  have h3 (ω : DyadicTorus k → Spin N) : z * (block (2 ^ i) (fun y => F (ω y)) x -
      (Fintype.card (DyadicTorus k) : ℝ)⁻¹ * ∑ y, F (ω y)) = ∑ e, (z * g e) *
        (F (ω e.1) - F (ω (Large.target (dyadicProjection k) e))) := by
    rw [← block_full (fun y => F (ω y)) x, h1, Finset.mul_sum]
    simp only [mul_assoc]
  simp only [h3]
  refine (hR.edge F hF fun e => z * g e).trans (Real.exp_le_exp.mpr ?_)
  simp only [mul_pow, ← Finset.mul_sum]
  have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC.le (sq_nonneg z))
  linarith

theorem continuous_spatial {F : Spin N → ℝ} (hF : Continuous F) :
    Continuous fun ω : DyadicTorus k → Spin N =>
      (Fintype.card (DyadicTorus k) : ℝ)⁻¹ * ∑ y, F (ω y) :=
  continuous_const.mul (continuous_finsetSum _ fun y _ => continuous_site hF y)

/-- The mean of a one-site reading does not depend on the site. -/
theorem Regular.mean_site (hR : Regular μ A C r) (hC : 0 < C) {F : Spin N → ℝ} (hF : F ∈ A)
    (x : DyadicTorus k) : ∫ ω, F (ω x) ∂μ =
      ∫ ω, (Fintype.card (DyadicTorus k) : ℝ)⁻¹ * ∑ y, F (ω y) ∂μ := by
  have hc := hR.continuous F hF
  have h := mean_zero_of_exp ((continuous_block hc (2 ^ 0) x).sub (continuous_spatial hc))
    (by positivity : 0 < C * (121 / (2:ℝ) ^ 0)) (hR.table hC hF (Nat.zero_le _) x)
  simp only [pow_zero, block_one, Pi.sub_apply] at h
  rw [integral_sub (integrable_continuous (continuous_site hc x))
    (integrable_continuous (continuous_spatial hc))] at h
  exact sub_eq_zero.mp h

/-- The block averages are close to the mean. -/
theorem Regular.low (hR : Regular μ A C r) (hC : 0 < C) {F : Spin N → ℝ} (hF : F ∈ A) {i : ℕ}
    (hi : i ≤ k + 2) (x : DyadicTorus k) :
    ∫ ω, (block (2 ^ i) (fun y => F (ω y)) x - ∫ ω, F (ω x) ∂μ) ^ 2 ∂μ ≤
      1936 * C / (2:ℝ) ^ i + 2 * r := by
  have hc := hR.continuous F hF
  have h1 := second_moment_le ((continuous_block hc (2 ^ i) x).sub (continuous_spatial hc))
    (by positivity : 0 < C * (121 / (2:ℝ) ^ i)) (hR.table hC hF hi x)
  have h2 := hR.spatial F hF
  rw [hR.mean_site hC hF x]
  set m := ∫ ω, (Fintype.card (DyadicTorus k) : ℝ)⁻¹ * ∑ y, F (ω y) ∂μ
  have c1 : Continuous fun ω : DyadicTorus k → Spin N => (block (2 ^ i) (fun y => F (ω y)) x -
      (Fintype.card (DyadicTorus k) : ℝ)⁻¹ * ∑ y, F (ω y)) ^ 2 :=
    ((continuous_block hc (2 ^ i) x).sub (continuous_spatial hc)).pow 2
  have c2 : Continuous fun ω : DyadicTorus k → Spin N =>
      ((Fintype.card (DyadicTorus k) : ℝ)⁻¹ * ∑ y, F (ω y) - m) ^ 2 :=
    ((continuous_spatial hc).sub continuous_const).pow 2
  have h3 := integral_mono (μ := μ) (integrable_continuous
    (((continuous_block hc (2 ^ i) x).sub (continuous_const (y := m))).pow 2))
    ((integrable_continuous (c1.const_mul 2)).add (integrable_continuous (c2.const_mul 2)))
    fun ω => add_sq_two_le (block (2 ^ i) (fun y => F (ω y)) x)
      ((Fintype.card (DyadicTorus k) : ℝ)⁻¹ * ∑ y, F (ω y)) m
  have h6 := integral_add (integrable_continuous (μ := μ) (c1.const_mul 2))
    (integrable_continuous (μ := μ) (c2.const_mul 2))
  refine h3.trans (h6.le.trans ?_)
  rw [integral_const_mul, integral_const_mul]
  have h4 : 8 * (C * (121 / (2:ℝ) ^ i)) * 2 = 1936 * C / (2:ℝ) ^ i := by ring
  have h5 := mul_le_mul_of_nonneg_left h1 (zero_le_two (α := ℝ))
  simp only [Pi.sub_apply] at h5
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record
end
