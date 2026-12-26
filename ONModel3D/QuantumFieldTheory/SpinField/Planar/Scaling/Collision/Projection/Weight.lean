module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Matrix.Endpoint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Factor

/-! The central and adjacent allocations fix the slope of the right
endpoint. Both choices of the dose sign stay bounded after the same
positive normalization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection

open Filter Terminal.Matrix
open Collision.Evolution (size)
open scoped Topology

theorem coefficient_pos (k : ℕ) : 0 < coefficient k := by
  have hc := Nat.choose_pos (by omega : k+2 ≤ 2*k+2)
  exact div_pos (Nat.cast_pos.mpr hc) (pow_pos zero_lt_two _)

theorem remoteWeight_pos (d : ℕ) : 0 < remoteWeight d := by
  have hc := Nat.choose_pos (by omega : d ≤ 2*d)
  exact div_pos (Nat.cast_pos.mpr hc) (pow_pos zero_lt_two _)

theorem unit_pos (Δ : ℝ) {R : ℝ} (hr : 0 < R) (k : ℕ) : 0 < unit Δ R k :=
  pow_pos (Ring.factor_pos Δ hr) _

theorem proper (k : ℕ) : ∃ s : ℝ, Proper k s := by
  have hk : 1 < ((k+2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < k+2)
  have hp := sub_pos.mpr (inv_lt_one_of_one_lt₀ hk)
  refine ⟨√(1 - ((k+2 : ℕ) : ℝ)⁻¹), Real.sqrt_pos.mpr hp, ?_, Real.sq_sqrt hp.le⟩
  rw [Real.sqrt_lt' zero_lt_one, one_pow]
  exact sub_lt_self _ (inv_pos.mpr (zero_lt_one.trans hk))

variable {k : ℕ} {s : ℝ}

theorem Proper.ratio (hs : Proper k s) :
    ((2*k+2).choose (k+1) : ℝ) = ((2*k+2).choose (k+2) : ℝ) * (s^2)⁻¹ := by
  have hc := Nat.choose_succ_right_eq (2*k+2) (k+1)
  rw [show 2*k+2 - (k+1) = k+1 by omega] at hc
  have hk : ((k+2 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← div_eq_mul_inv, eq_div_iff (pow_ne_zero 2 hs.1.ne'), hs.2.2]
  apply mul_right_cancel₀ hk
  rw [mul_assoc, sub_mul, one_mul, inv_mul_cancel₀ hk,
    show ((k+2 : ℕ) : ℝ) - 1 = ((k+1 : ℕ) : ℝ) by push_cast; ring]
  exact_mod_cast hc.symm

theorem Proper.scale_pos (hs : Proper k s) (T : ℝ) : 0 < scale s T :=
  mul_pos (div_pos (Real.exp_pos _) (plusCoeff_pos hs.1 hs.2.1 (by norm_num : (-1:ℝ) ≤ 1)))
    (div_pos (Real.exp_pos _) (minusCoeff_pos hs.1 hs.2.1 le_rfl))

theorem Proper.tendsto_X (hs : Proper k s) : Tendsto (X s) atTop (𝓝 (lead s)) :=
  (paired hs.1 hs.2.1).fst_nhds

theorem Proper.tendsto_Y (hs : Proper k s) :
    Tendsto (fun T => Y s T false) atTop (𝓝 (tail s)) :=
  (paired hs.1 hs.2.1).snd_nhds

theorem Proper.forward_limit (hs : Proper k s) :
    Tendsto (fun T => Y s T true) atTop
      (𝓝 ((minusCoeff s left)⁻¹ • (plusCoeff s left • ((1,s⁻¹) : ℝ × ℝ)))) := by
  refine ((right_forward hs.1 1).const_smul (minusCoeff s left)⁻¹).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  simp only [Y, scaleY, Coupled.time, ↓reduceIte, abs_neg, abs_of_nonneg hT, smul_smul,
    div_eq_inv_mul, right]

private theorem size_limit {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} (hf : Tendsto f atTop (𝓝 v)) :
    Tendsto (fun T => size (f T)) atTop (𝓝 (size v)) :=
  hf.fst_nhds.abs.add hf.snd_nhds.abs

theorem Proper.bounded (hs : Proper k s) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ T in atTop, size (X s T) ≤ M ∧ ∀ p : Bool, size (Y s T p) ≤ M := by
  obtain ⟨M, hM⟩ := ((size_limit hs.tendsto_X).max
    ((size_limit hs.tendsto_Y).max (size_limit hs.forward_limit))).isBoundedUnder_le
  refine ⟨max 1 M, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [eventually_map.mp hM] with T hT
  obtain ⟨hx, hy⟩ := max_le_iff.mp (hT.trans (le_max_right 1 M))
  exact ⟨hx, fun p => by cases p; exact (max_le_iff.mp hy).1; exact (max_le_iff.mp hy).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection
