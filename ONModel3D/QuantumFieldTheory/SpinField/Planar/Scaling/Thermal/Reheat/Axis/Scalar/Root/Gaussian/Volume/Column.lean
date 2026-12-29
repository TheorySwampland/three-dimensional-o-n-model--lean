module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer.Extent
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer.Extent
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer.Column

/-! The bounds for adjacent normalized columns are uniform over
free boxes containing the two grids. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology ENNReal

private theorem volume_column_le (d : Design) (b : Length.Band) (a : Spacing)
    (j : ℕ) {p N : ℕ} (hp : 1 ≤ p) (hℓ : 4 ≤ span a j)
    (hN : Grid.Net.reach (span a j) (d.trim j) ≤ N) (i t : Fin 3) :
    lpNorm (d.column b a j i t) p (XY.freeLaw b (box N)).toMeasure ≤ momentPrice d p j := by
  have ha : 0 < a.val := a.property
  have hi : (span a j)⁻¹ ≤ a.val * (2 * (fraction j)⁻¹) := by
    rw [span,mul_inv,← mul_assoc,mul_comm a.val]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (fraction_pos j).le)
    exact (inv_anti₀ (Nat.cast_pos.mpr (meshRadius_pos _)) (Nat.cast_le.mpr
      (Nat.le_add_right _ j))).trans (inv_meshRadius_le a)
  let μ := (XY.freeLaw b (box N)).toMeasure
  have hb : lpNorm (d.step b a j i t) p μ ≤ a.val ^ 3 * momentPrice d p j := by
    have ht := pow_le_pow_left₀ (inv_nonneg.mpr (span_pos a j).le) hi 3
    have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (d.cost_pos p).le)
      (by positivity : 0 ≤ d.trim j^24)
    exact (d.volume_root_lp b hℓ (d.trim_one j) hp hN i t).trans
      (hu.trans_eq (by unfold momentPrice; ring))
  change lpNorm ((a.val^3)⁻¹ • d.step b a j i t) p μ ≤ _
  have hmul : 0 ≤ (a.val^3)⁻¹ := inv_nonneg.mpr (pow_nonneg ha.le _)
  rw [lpNorm_const_smul,show ∀ x : ℝ, (↑‖x‖₊ : ℝ) = ‖x‖ from fun _ => rfl,
    Real.norm_eq_abs,abs_of_nonneg hmul]
  exact (mul_le_mul_of_nonneg_left hb hmul).trans_eq (by
    rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero 3 ha.ne'),one_mul])

theorem volume_moment (d : Design) {p : ℕ} (hp : 1 ≤ p) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ {a : ℕ → Spacing}, Vanishing a →
      ∀ᶠ k in atTop, ∀ (b : Length.Band) (i t : Fin 3) (n : ℕ), 2*d.extent (a k) j ≤ n →
      lpNorm (d.column b (a k) (j+1) i t - d.column b (a k) j i t) p
        (XY.freeLaw b (box (4*n))).toMeasure ≤ fraction j ^ (-(3+ε)) := by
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
  filter_upwards [ht.eventually_le_const zero_lt_one] with j hj
  have hb : momentPrice d p (j+1) + momentPrice d p j ≤ fraction j ^ (-(3+ε)) := by
    rw [Real.rpow_neg (fraction_pos j).le,← one_div,
      le_div_iff₀ (Real.rpow_pos_of_pos (fraction_pos j) _)]
    nlinarith only [hj]
  intro a ha
  filter_upwards [(span_large ha j).eventually_ge_atTop 4,
    (span_large ha (j+1)).eventually_ge_atTop 4] with k hk hk' b i t n hn
  have h₃ := d.reach_at (a k) (j+1)
  have h₂ := (d.reach_at (a k) j).trans
    ((adjacent (a k) j).radius_le d.hA (by norm_num : (0:ℝ) ≤ 204))
  unfold extent at hn
  have hn₀ : Grid.Net.reach (span (a k) j) (d.trim j) ≤ 4*n := by omega
  have hn₁ : Grid.Net.reach (span (a k) (j+1)) (d.trim (j+1)) ≤ 4*n := by omega
  have hc := (d.column_continuous b (a k) (j+1) i t).memLp_of_hasCompactSupport
    (μ := (XY.freeLaw b (box (4*n))).toMeasure) (p := (p : ℝ≥0∞)) (.of_compactSpace _)
  have hp' : 1 ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
  exact ((lpNorm_sub_le hc hp').trans
    (add_le_add (d.volume_column_le b (a k) (j+1) hp hk' hn₁ i t)
      (d.volume_column_le b (a k) j hp hk hn₀ i t))).trans hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
