module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Second
import Mathlib.Tactic

/-! A product of two conditional covariances costs the product of
the two support weights. Apply the eighth-power tail to the cheaper
pair and keep the other covariance bounded pointwise. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset MeasureTheory
open Sign (axis action)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {N : ℕ+} {β h K : ℝ} {p : Site →+ T} {a : T → T → ℝ}
  {μ : Measure (T → Spin N)} [IsProbabilityMeasure μ]

variable {A B U V : ℝ} {s t u v : Finset T}
  {X Y Z W : (T → Spin N) → (T → ℤˣ) → ℝ}

theorem Budget.bound_cov_sq (ha : Budget μ (action β p h) K a) (hb : 0 ≤ β)
    (hx : Reading X s A) (hy : Reading Y t B) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Bound μ (fun σ => cov (action β p h) σ (X σ) (Y σ)) (2 * (A * B) * (rect a s t)^2) := by
  refine Bound.of_cut (continuous_cov Sign.continuous_action hx.continuous hy.continuous)
    (continuous_link (H := action β p h) Sign.continuous_action s t) (by positivity) (sq_nonneg _)
    (fun σ => cov_abs _ σ (hx.valid σ).bound (hy.valid σ).bound) (fun σ => ?_) ?_
  · exact ((hx.valid σ).cov_le (hy.valid σ) hb p h σ).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (mul_nonneg hA hB) one_le_two)
        (link_nonneg _ _ _ _))
  rw [← pow_mul]
  exact ha.integral_link Sign.continuous_action s t

theorem Budget.bound_product (ha : Budget μ (action β p h) K a) (hb : 0 ≤ β)
    (hx : Reading X s A) (hy : Reading Y t B) (hz : Reading Z u U) (hw : Reading W v V)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    Bound μ (fun σ => cov (action β p h) σ (X σ) (Y σ) *
      cov (action β p h) σ (Z σ) (W σ)) (4 * (A * B * (U * V)) * (rect a s t * rect a u v)) := by
  rcases le_total (rect a s t) (rect a u v) with he | he
  · have hu := (ha.bound_cov_sq hb hx hy hA hB).mul
      (continuous_cov (H := action β p h) Sign.continuous_action hz.continuous hw.continuous)
      (by positivity : (0:ℝ) ≤ 2 * (U * V))
      (fun σ => cov_abs _ σ (hz.valid σ).bound (hw.valid σ).bound)
    simp_rw [mul_comm (cov _ _ (Z _) (W _))] at hu
    refine hu.mono ?_
    rw [sq]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he (ha.rect_nonneg _ _)) (by positivity : 0 ≤ 2 * (A * B)))
      (by positivity : 0 ≤ 2 * (U * V))).trans_eq (by ring)
  refine ((ha.bound_cov_sq hb hz hw hU hV).mul
    (continuous_cov (H := action β p h) Sign.continuous_action hx.continuous hy.continuous)
    (by positivity : (0:ℝ) ≤ 2 * (A * B))
    (fun σ => cov_abs _ σ (hx.valid σ).bound (hy.valid σ).bound)).mono ?_
  rw [sq]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he (ha.rect_nonneg _ _)) (by positivity : 0 ≤ 2 * (U * V)))
    (by positivity : 0 ≤ 2 * (A * B))).trans_eq (by ring)

theorem Budget.bound_pair (ha : Budget μ (action β p h) K a) (hb : 0 ≤ β)
    (hx : Reading X s A) (hy : Reading Y t B) (hz : Reading Z u U)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hU : 0 ≤ U) :
    Bound μ (fun σ => cov (action β p h) σ (X σ) (Y σ) *
      cov (action β p h) σ (sample σ) (Z σ)) (8 * (A * B * U) * rect a s t * pop p a u) := by
  let H := action (N := N) β p h
  let b x := rect a (near p x) u
  let d := 4 * (A * B * U) * rect a s t
  have hd : 0 ≤ d := mul_nonneg (by positivity) (ha.rect_nonneg _ _)
  have hxy (x y : T) : Bound μ (fun σ => cov H σ (X σ) (Y σ) * cov H σ (token x y σ) (Z σ))
      (d * (b x + b y)) := by
    refine (ha.bound_product hb hx hy (token_reading N p x y) hz hA hB zero_le_one hU).mono ?_
    rw [one_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha.rect_union _ _ _) hd
  have he (σ : T → Spin N) :
      cov H σ (X σ) (Y σ) * cov H σ (sample σ) (Z σ) =
      (∑ x, ∑ y, cov H σ (X σ) (Y σ) * cov H σ (token x y σ) (Z σ)) / Fintype.card T := by
    rw [sample_tokens,cov_add,cov_const,add_zero,cov_div,cov_sum,← mul_div_assoc,mul_sum]
    refine congrArg (· / (Fintype.card T : ℝ)) (sum_congr rfl fun _ _ => ?_)
    rw [cov_sum,mul_sum]
  change Bound μ (fun σ => cov H σ (X σ) (Y σ) * cov H σ (sample σ) (Z σ)) _
  simp_rw [he]
  refine (Bound.double (b := fun x y => d * (b x + b y))
    (g := fun x y σ => cov H σ (X σ) (Y σ) * cov H σ (token x y σ) (Z σ)) hxy).mono ?_
  change _ ≤ 8 * (A * B * U) * rect a s t * ∑ x, b x
  simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  have hv : 0 < (Fintype.card T : ℝ) := by positivity
  unfold d
  apply le_of_eq
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
