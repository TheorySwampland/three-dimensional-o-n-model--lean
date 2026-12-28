module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Reading
import Mathlib.Tactic.FieldSimp

/-! # Successive radial readings of a cubic Laurent expansion -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole

open Filter
open scoped Topology

variable {f g : ℝ → ℝ} {a b c C : ℝ}

def Laurent (f : ℝ → ℝ) : Prop :=
  ∃ a b c C : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), |f t - (a/t^3 + b/t^2 + c/t)| ≤ C

theorem Laurent.scale (h : Laurent f) (s : ℝ)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), g t = s * f t) : Laurent g := by
  obtain ⟨a,b,c,C,h⟩ := h
  refine ⟨s*a,s*b,s*c,|s| * C,?_⟩
  filter_upwards [h,he] with t ht hg
  rw [hg,mul_div_assoc,mul_div_assoc,mul_div_assoc,← mul_add,← mul_add,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left ht (abs_nonneg s)

private theorem remainder (h : ∀ᶠ t in 𝓝[>] (0:ℝ), |f t - g t| ≤ C)
    {j : ℕ} (hj : 0 < j) (hg : Tendsto (fun t => t^j * g t) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun t => t^j * f t) (𝓝[>] 0) (𝓝 a) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hz := (ht.pow j).mul_const C
  rw [zero_pow hj.ne',zero_mul] at hz
  have hd : Tendsto (fun t => t^j * (f t - g t)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [h,self_mem_nhdsWithin] with t hC ht'
    have hpos := pow_nonneg (show 0 < t from ht').le j
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_left hC hpos
  simpa only [mul_sub,sub_add_cancel,zero_add] using hd.add hg

private theorem third_read (h : ∀ᶠ t in 𝓝[>] (0:ℝ), |f t - (a/t^3+b/t^2+c/t)| ≤ C) :
    Tendsto (fun t => t^3 * f t) (𝓝[>] 0) (𝓝 a) := by
  refine remainder h (by decide) ?_
  have ht : Tendsto (fun t : ℝ => a+b*t+c*t^2) (𝓝[>] 0) (𝓝 a) := by
    have hc : Continuous (fun t : ℝ => a+b*t+c*t^2) := by fun_prop
    simpa using! (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hn : 0 < t := ht'
  field_simp

private theorem second_read (h : ∀ᶠ t in 𝓝[>] (0:ℝ), |f t - (b/t^2+c/t)| ≤ C) :
    Tendsto (fun t => t^2 * f t) (𝓝[>] 0) (𝓝 b) := by
  refine remainder h (by decide) ?_
  have ht : Tendsto (fun t : ℝ => b+c*t) (𝓝[>] 0) (𝓝 b) := by
    have hc : Continuous (fun t : ℝ => b+c*t) := by fun_prop
    simpa using! (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hn : 0 < t := ht'
  field_simp

theorem Laurent.cubic (h : Laurent f) :
    ∃ a, Tendsto (fun t => t^3*f t) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨_,_,_,_,h⟩ := h
  exact ⟨_,third_read h⟩

theorem Laurent.quadratic (h : Laurent f)
    (h3 : Tendsto (fun t => t^3 * f t) (𝓝[>] 0) (𝓝 0)) :
    ∃ a, Tendsto (fun t => t^2*f t) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨a,b,c,C,h⟩ := h
  have he := tendsto_nhds_unique (third_read h) h3
  simp only [he,zero_div,zero_add] at h
  exact ⟨_,second_read h⟩

theorem Laurent.linear (h : Laurent f)
    (h3 : Tendsto (fun t => t^3 * f t) (𝓝[>] 0) (𝓝 0))
    (h2 : Tendsto (fun t => t^2 * f t) (𝓝[>] 0) (𝓝 0)) :
    ∃ a, Tendsto (fun t => t^1*f t) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨a,b,c,C,h⟩ := h
  have he := tendsto_nhds_unique (third_read h) h3
  simp only [he,zero_div,zero_add] at h
  have he' := tendsto_nhds_unique (second_read h) h2
  simp only [he',zero_div,zero_add] at h
  refine ⟨c,remainder h (by decide) (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [pow_one,mul_div_cancel₀ _ (show 0 < t from ht).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole
end
