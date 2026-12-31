module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angle.Bound
import Mathlib.Tactic.Ring

/-! Start at order ten, where the continuation vanishes at the
puncture. Orders above three also vanish along the real ray. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle

open Complex Filter Set
open scoped Classical Topology

variable {f : ℂ → ℂ}

def weighted (f : ℂ → ℂ) (k : ℕ) (t : ℂ) := t^k * angular f t

theorem Slice.tenth (h : Slice f) :
    Tendsto (weighted f 10) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨C,hC⟩ := h.bounded
  have ht : Tendsto (fun t : ℂ => ‖t‖*C) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [id_eq,norm_zero,zero_mul] using
      ((continuous_id.tendsto (0:ℂ)).norm.mul_const C).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0:ℂ) zero_lt_one)] with t hn hu
  rw [weighted,norm_mul,norm_pow,show (10:ℕ) = 1+9 by decide,pow_add,pow_one,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC _ hn
    (by rw [Metric.mem_ball,dist_zero_right] at hu; exact hu.le)) (norm_nonneg _)

theorem Slice.real_decay (h : Slice f) {k : ℕ} (hk : 3 < k) :
    Tendsto (fun r : ℝ => weighted f k r) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hC⟩ := h.real_bound
  have hs : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun r : ℝ => r^(k-3)*C) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (Nat.sub_pos_of_lt hk).ne',zero_mul] using ((hs.pow (k-3)).mul_const C)
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [self_mem_nhdsWithin,hs.eventually (gt_mem_nhds zero_lt_one)] with r hp hr
  have hr₀ : 0 < r := hp
  rw [weighted,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos hr₀]
  calc
    _ = r^(k-3)*(r^3*‖angular f r‖) := by
      rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hk.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hC r hr₀ (le_of_lt hr))
      (pow_nonneg hr₀.le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle
end
