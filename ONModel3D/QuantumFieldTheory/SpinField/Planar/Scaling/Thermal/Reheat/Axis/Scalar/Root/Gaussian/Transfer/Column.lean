module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Column
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Weight

/-! A fixed higher moment of the difference between adjacent stress
columns pays the cubic density and any positive additional power. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction
open scoped Topology ENNReal

private def momentPrice (d : Design) (p j : ℕ) : ℝ :=
  d.cost p * (2 * (fraction j)⁻¹)^3 * d.trim j^24

private theorem column_lp (d : Design) {a : ℕ → Spacing} (ha : Vanishing a)
    {p : ℕ} (hp : 1 ≤ p) (j : ℕ) :
    ∀ᶠ k in atTop, ∀ (b : Length.Band) (i t : Fin 3),
      lpNorm (d.column b (a k) j i t) p (XY.freeState b).toMeasure ≤ momentPrice d p j := by
  filter_upwards [(span_large ha j).eventually_ge_atTop 4] with k hk b i t
  let s := a k
  have hs : 0 < s.val := s.property
  have hi : (span s j)⁻¹ ≤ s.val * (2 * (fraction j)⁻¹) := by
    rw [span,mul_inv,← mul_assoc,mul_comm s.val]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (fraction_pos j).le)
    exact (inv_anti₀ (Nat.cast_pos.mpr (meshRadius_pos _)) (Nat.cast_le.mpr
      (Nat.le_add_right _ j))).trans (inv_meshRadius_le s)
  have hb : lpNorm (d.step b s j i t) p (XY.freeState b).toMeasure ≤
      s.val ^ 3 * momentPrice d p j := by
    have ht := pow_le_pow_left₀ (inv_nonneg.mpr (span_pos s j).le) hi 3
    have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (d.cost_pos p).le)
      (by positivity : 0 ≤ d.trim j^24)
    exact (d.root_lp b hk (d.trim_one j) hp i t).trans
      (hu.trans_eq (by unfold momentPrice; ring))
  change lpNorm ((s.val^3)⁻¹ • d.step b s j i t) p (XY.freeState b).toMeasure ≤ _
  have hmul : 0 ≤ (s.val^3)⁻¹ := inv_nonneg.mpr (pow_nonneg hs.le _)
  rw [lpNorm_const_smul,show ∀ x : ℝ, (↑‖x‖₊ : ℝ) = ‖x‖ from fun _ => rfl,
    Real.norm_eq_abs,abs_of_nonneg hmul]
  exact (mul_le_mul_of_nonneg_left hb hmul).trans_eq (by
    rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero 3 hs.ne'),one_mul])

private theorem weighted_price (d : Design) (p : ℕ) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun j => fraction j ^ (3+ε) * momentPrice d p j) atTop (𝓝 0) := by
  have hz := fraction_bound.tendsto_zero.rpow_const (p := ε/2) (.inr (half_pos he).le)
  rw [Real.zero_rpow (half_pos he).ne'] at hz
  have h : Tendsto (fun j => fraction j ^ ε * d.trim j^24) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun j =>
      mul_nonneg (Real.rpow_nonneg (fraction_pos j).le _) (pow_nonneg (zero_le_one.trans (d.trim_one j)) _))
      ?_ hz
    filter_upwards [Mesh.absorb_depth fraction_bound he d.A 24] with j hj
    simpa only [trim,Real.rpow_ofNat] using hj
  have ht := h.const_mul (8 * d.cost p)
  rw [mul_zero] at ht
  refine ht.congr fun j => ?_
  have hf := fraction_pos j
  unfold momentPrice
  rw [Real.rpow_add hf,show fraction j ^ (3:ℝ) = fraction j ^ 3 by norm_cast,
    mul_pow,inv_pow]
  have hf_cancel : fraction j ^ 3 * (fraction j)⁻¹ ^ 3 = 1 := by
    rw [← mul_pow,mul_inv_cancel₀ hf.ne',one_pow]
  calc
    _ = (fraction j ^ 3 * (fraction j)⁻¹ ^ 3) *
        (8 * d.cost p * (fraction j ^ ε * d.trim j^24)) := by rw [hf_cancel,one_mul]
    _ = _ := by ring

theorem difference_moment (d : Design) {p : ℕ} (hp : 1 ≤ p) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ {a : ℕ → Spacing}, Vanishing a →
      ∀ᶠ k in atTop, ∀ (b : Length.Band) (i t : Fin 3),
      lpNorm (d.column b (a k) (j+1) i t - d.column b (a k) j i t) p
        (XY.freeState b).toMeasure ≤ fraction j ^ (-(3+ε)) := by
  have h₀ := weighted_price d p he
  have hs : Tendsto (fun j : ℕ => j+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  have h₁ : Tendsto (fun j => fraction j ^ (3+ε) * momentPrice d p (j+1)) atTop (𝓝 0) := by
    have h := (h₀.comp hs).const_mul ((2:ℝ)^(3+ε))
    rw [mul_zero] at h
    refine h.congr fun j => ?_
    have heq : (2:ℝ) * fraction (j+1) = fraction j := by rw [fraction_succ]; ring
    change (2:ℝ)^(3+ε) * (fraction (j+1) ^ (3+ε) * momentPrice d p (j+1)) = _
    rw [← mul_assoc,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (fraction_pos (j+1)).le,heq]
  have ht := h₀.add h₁
  rw [zero_add] at ht
  have h := ht.eventually_le_const zero_lt_one
  filter_upwards [h] with j hj
  have hb : momentPrice d p (j+1) + momentPrice d p j ≤ fraction j ^ (-(3+ε)) := by
    rw [Real.rpow_neg (fraction_pos j).le,← one_div,
      le_div_iff₀ (Real.rpow_pos_of_pos (fraction_pos j) _)]
    nlinarith only [hj]
  intro a ha
  filter_upwards [column_lp d ha hp j,column_lp d ha hp (j+1)] with k hk hk' b i t
  have hc := (d.column_continuous b (a k) (j+1) i t).memLp_of_hasCompactSupport
    (μ := (XY.freeState b).toMeasure) (p := (p : ℝ≥0∞)) (.of_compactSpace _)
  have hp' : 1 ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
  exact ((lpNorm_sub_le hc hp').trans (add_le_add (hk' b i t) (hk b i t))).trans hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
