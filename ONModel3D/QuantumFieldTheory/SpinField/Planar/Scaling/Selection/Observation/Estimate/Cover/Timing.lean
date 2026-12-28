module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Layout
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every occupied shell uses a clock displacement bounded by the
logarithms of the two physical cutoffs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover

open Critical Finset Filter
open Contact (width)
open Speed (spacing error)

variable {a : Spacing} {m k : ℕ} {s h ξ σ t : ℝ} {d : ℤ} {z : Site}

theorem Sizes.radii (p : Sizes a s h m) (hz : z ∈ offsets a m (horizon a s) d) :
    s^2 / 8 ≤ Real.exp d ∧ Real.exp d ≤ 360 / s^2 := by
  have hr := (mem_offsets.mp hz).1
  obtain ⟨hu,hl⟩ := mem_sdiff.mp hr
  have hm : (8:ℝ) ≤ m := by exact_mod_cast p.cells
  have ha : 0 < a.val := a.property
  have hs := p.positive
  have h₁ : (↑(m-1:ℕ):ℝ) < ‖z‖ := lt_of_not_ge (mt mem_box_norm.mpr hl)
  rw [Nat.cast_sub (by have := p.cells; omega),Nat.cast_one] at h₁
  have h₂ := mem_box_norm.mp hu
  rw [Nat.cast_mul,Nat.cast_ofNat] at h₂
  constructor
  · refine le_trans ?_ (offset_bounds hz).1
    have hv : (m:ℝ) ≤ 2*‖z‖ := by linarith only [hm,h₁]
    linarith only [mul_le_mul_of_nonneg_left hv ha.le,p.low]
  · refine ((offset_bounds hz).2.le.trans (mul_le_mul_of_nonneg_right
      Real.exp_one_lt_three.le (by positivity))).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h₂ ha.le,p.horizon_bounds.2,
      show (360:ℝ)/s^2 = 9 * (40/s^2) by ring]

theorem occupied {M : ℕ} (hk : k ∈ levels a m M) :
    ∃ z, z ∈ offsets a m M (unpack k).1 := by
  obtain ⟨⟨d,c⟩,hd,rfl⟩ := mem_image.mp hk
  obtain ⟨z,hz,he⟩ := mem_image.mp (mem_product.mp hd).1
  exact ⟨z,mem_offsets.mpr ⟨hz,by rw [unpack_pack]; exact he⟩⟩

theorem Sizes.log_bound (p : Sizes a s h m) (hk : k ∈ levels a m (horizon a s)) :
    |((unpack k).1:ℝ)| ≤ Real.log 360 - 2 * Real.log s := by
  have hs := p.positive
  obtain ⟨z,hz⟩ := occupied hk
  obtain ⟨hl,hu⟩ := p.radii hz
  have h₁ := Real.log_le_log (by positivity) hl
  have h₂ := Real.log_le_log (Real.exp_pos _) hu
  rw [Real.log_exp,Real.log_div (by positivity) (by norm_num),Real.log_pow,Nat.cast_two] at h₁
  rw [Real.log_exp,Real.log_div (by norm_num) (by positivity),Real.log_pow,Nat.cast_two] at h₂
  have h₃ := Real.log_le_log (by norm_num : (0:ℝ) < 8) (by norm_num : (8:ℝ) ≤ 360)
  exact abs_le.mpr ⟨by linarith only [h₁,h₃],h₂⟩

theorem Sizes.time (p : Sizes (spacing t) (error ξ t ^ σ) h m)
    (hk : k ∈ levels (spacing t) m (horizon (spacing t) (error ξ t ^ σ))) :
    (k:ℝ) * interval ≤ 2 * σ * t^ξ + Real.log 360 + 1 := by
  have h₁ := (shift hk).2.trans (add_le_add_left (p.log_bound hk) _)
  rw [Real.log_rpow (Speed.error_pos ξ t),error,Real.log_exp] at h₁
  linarith only [h₁]

theorem eventually_period (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) (L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      ∀ k ∈ levels (spacing t) (width ξ (2*σ) t) (horizon (spacing t) (error ξ t ^ σ)),
        (k:ℝ) * interval + L ≤ C * t^ξ := by
  have h₀ := Real.log_pos (by norm_num : (1:ℝ) < 360)
  refine ⟨2*σ + |L| + Real.log 360 + 1,by positivity,?_⟩
  filter_upwards [eventually_sizes hξ hξ₁ hσ zero_lt_one le_rfl,
    eventually_ge_atTop 1] with t ht hu k hk
  have hv := Real.one_le_rpow hu hξ.le
  have hw := le_mul_of_one_le_right
    (by positivity : 0 ≤ |L| + Real.log 360 + 1) hv
  linarith only [ht.time hk,hw,le_abs_self L]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover
