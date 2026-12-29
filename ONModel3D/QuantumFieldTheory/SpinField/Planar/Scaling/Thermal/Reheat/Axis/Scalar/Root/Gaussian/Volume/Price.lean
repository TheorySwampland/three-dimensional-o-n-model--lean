module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Range
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Weight

/-! A positive power of the report fraction absorbs the logarithmic
cutoff cost and the change to the next dyadic grid. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter Stress.Fixed.Construction
open scoped Topology

theorem scaling_price (d : Design) {q δ : ℝ} (hq : 0 ≤ q) (hd : 0 < δ) :
    ∀ᶠ j in atTop, ∀ a : Spacing,
      (a.val^3)⁻¹ * ((span a (j+1))⁻¹ ^ 3 * d.trim (j+1) ^ q) ≤ heightBound δ j := by
  let e := δ/4
  have he : 0 < e := by unfold e; positivity
  have hz := fraction_bound.tendsto_zero.rpow_const (p := e/2) (.inr (half_pos he).le)
  rw [Real.zero_rpow (half_pos he).ne'] at hz
  have h₀ : Tendsto (fun j => fraction j ^ e * d.trim j ^ q) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun j =>
      mul_nonneg (Real.rpow_nonneg (fraction_pos j).le _)
        (zero_le_one.trans (Real.one_le_rpow (d.trim_one j) hq))) ?_ hz
    filter_upwards [Mesh.absorb_depth fraction_bound he d.A q] with j hj
    exact hj
  have hs : Tendsto (fun j : ℕ => j+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  have ht : Tendsto (fun j => 64 * (fraction j ^ e * d.trim (j+1) ^ q)) atTop (𝓝 0) := by
    have h := (h₀.comp hs).const_mul (64 * (2:ℝ)^e)
    rw [mul_zero] at h
    refine h.congr fun j => ?_
    have hf : (2:ℝ) * fraction (j+1) = fraction j := by rw [fraction_succ]; ring
    change (64 * (2:ℝ)^e) * (fraction (j+1) ^ e * d.trim (j+1) ^ q) = _
    rw [← hf,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (fraction_pos (j+1)).le]
    ring
  filter_upwards [ht.eventually_le_const zero_lt_one] with j hj a
  have ha : 0 < a.val := a.property
  have hf := fraction_pos j
  have hl : (level a (j+1) : ℝ)⁻¹ ≤ 2*a.val :=
    (inv_anti₀ (Nat.cast_pos.mpr (meshRadius_pos a)) (Nat.cast_le.mpr
      (Nat.le_add_right _ _))).trans (inv_meshRadius_le a)
  have hi : (span a (j+1))⁻¹ ≤ a.val * (4 * (fraction j)⁻¹) := by
    rw [span,mul_inv,fraction_succ,inv_div,div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq (by ring)
  calc
    _ ≤ (a.val^3)⁻¹ * ((a.val * (4 * (fraction j)⁻¹))^3 * d.trim (j+1) ^ q) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr (span_pos a _).le) hi 3)
          (Real.rpow_nonneg (zero_le_one.trans (d.trim_one _)) _)) (by positivity)
    _ = 64 * (fraction j)⁻¹ ^ 3 * d.trim (j+1) ^ q := by
      rw [mul_pow a.val,mul_assoc (a.val^3) ((4*(fraction j)⁻¹)^3),
        ← mul_assoc (a.val^3)⁻¹ (a.val^3),
        inv_mul_cancel₀ (pow_ne_zero 3 ha.ne'),one_mul]
      ring
    _ ≤ heightBound δ j := by
      change _ ≤ fraction j ^ (-(3+e))
      rw [Real.rpow_neg hf.le,← one_div (fraction j ^ (3+e)),le_div_iff₀ (Real.rpow_pos_of_pos hf _),
        Real.rpow_add hf,show fraction j ^ (3:ℝ) = fraction j ^ 3 by norm_cast]
      have hcancel : (fraction j)⁻¹ ^ 3 * fraction j ^ 3 = 1 := by
        rw [← mul_pow,inv_mul_cancel₀ hf.ne',one_pow]
      calc
        _ = (64 * (fraction j ^ e * d.trim (j+1) ^ q)) *
            ((fraction j)⁻¹ ^ 3 * fraction j ^ 3) := by ring
        _ ≤ 1 := by rw [hcancel,mul_one]; exact hj

theorem lift_price {γ δ x : ℝ} (hγ : 7*δ ≤ γ) (hx : 0 < x) (hx' : x ≤ 1) :
    x^(3+γ) ≤ x^(3+7*δ) :=
  Real.rpow_le_rpow_of_exponent_ge hx hx' (by linarith only [hγ])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
