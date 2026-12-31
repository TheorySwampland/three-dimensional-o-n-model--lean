module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angle.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every positive Laurent order has zero limit. Above degree
three this follows from the real estimate. The even continuation
excludes odd orders. At degree two the two positive rays have
opposite leading signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle

open Complex Filter Set
open scoped Classical Topology

variable {f : ℂ → ℂ} {k : ℕ} {a : ℂ}

theorem positive_ray :
    Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact ofReal_ne_zero.mpr (show 0 < r from hr).ne'

theorem directed_ray {u : ℂ} (hu : u ≠ 0) :
    Tendsto (fun r : ℝ => u * (r:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [mul_zero] using (positive_ray.mono_right nhdsWithin_le_nhds).const_mul u
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact mul_ne_zero hu (ofReal_ne_zero.mpr (show 0 < r from hr).ne')

theorem Slice.odd_zero (h : Slice f) (hk : (-1:ℂ)^k = -1)
    (ht : Tendsto (weighted f k) (𝓝[≠] 0) (𝓝 a)) : a = 0 := by
  have he : a = -a := by
    refine tendsto_nhds_unique (ht.comp (directed_ray (u := -1) (by simp)))
      ((ht.comp positive_ray).neg.congr fun r => ?_)
    change -((r:ℂ)^k * angular f r) = (-1 * (r:ℂ))^k * angular f (-1 * (r:ℂ))
    rw [mul_pow,hk,neg_one_mul,neg_one_mul,h.flip,neg_mul]
  exact neg_eq_self.mp he.symm

theorem Slice.second_zero (h : Slice f)
    (ha : LocalPositive (fun x => f x)) (hd : LocalPositive (diagonal f))
    (ht : Tendsto (weighted f 2) (𝓝[≠] 0) (𝓝 a)) : a = 0 := by
  have hr := ht.comp positive_ray
  have hi := ht.comp (directed_ray I_ne_zero)
  have hr₀ : 0 ≤ a.re := by
    refine ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hr) ?_
    filter_upwards [self_mem_nhdsWithin] with r hp
    simp only [Function.comp_apply,weighted,← ofReal_pow,Complex.mul_re,
      ofReal_re,ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg (sq_nonneg _) (h.real_ray ha hp).1
  have hi₀ : a.re ≤ 0 := by
    refine le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hi) ?_
    filter_upwards [self_mem_nhdsWithin] with r hp
    change (weighted f 2 (I*r)).re ≤ 0
    rw [weighted,mul_pow,I_sq,neg_one_mul,neg_mul,Complex.neg_re,← ofReal_pow,
      Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    exact neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (h.imaginary_ray hd hp))
  refine Complex.ext (le_antisymm hi₀ hr₀) ?_
  have hm : Tendsto (fun r : ℝ => (weighted f 2 r).im) (𝓝[>] 0) (𝓝 (0:ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hp
    rw [weighted,← ofReal_pow,Complex.mul_im,ofReal_im,(h.real_ray ha hp).2,mul_zero,
      zero_mul,add_zero]
  exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hr) hm

theorem Slice.vanish (h : Slice f)
    (ha : LocalPositive (fun x => f x)) (hd : LocalPositive (diagonal f)) (hk : 0 < k)
    (ht : Tendsto (weighted f k) (𝓝[≠] 0) (𝓝 a)) : a = 0 := by
  rcases lt_or_ge 3 k with hu|hu
  · exact tendsto_nhds_unique (ht.comp positive_ray) (h.real_decay hu)
  have hk' : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk' with rfl|rfl|rfl
  · exact h.odd_zero (by norm_num) ht
  · exact h.second_zero ha hd ht
  · exact h.odd_zero (by norm_num) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle
end
