module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Arc.Arrival
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # A bounded outer time derivative suffices at zero

For a nonstationary vector on one side we allow a fixed linear
modulus of the discrepancy on the diameter. Both angular errors
vanish with the radius after normalizing the first mode. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc

open Filter MeasureTheory Set Complex
open scoped Real Topology

variable {ι : Type*} {l : Filter ι} [l.NeBot]
    {f g : ι → ℂ → ℂ} {F G : ℂ → ℂ} {r d C : ℝ} {z : ℂ}

def Track (l : Filter ι) (f g : ι → ℂ → ℂ) : Prop :=
  ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ ∀ᶠ i in l, ∀ x : ℝ,
    |x| ≤ d → ‖f i x - g i (-(x:ℂ))‖ ≤ C*|x|

private theorem compare_weight (hf : Interior l f F) (hg : Interior l g G)
    (hr : 0 < r) (hrd : r ≤ d) (hc : 0 ≤ C)
    (he : ∀ᶠ i in l, ∀ x : ℝ, |x| ≤ d → ‖f i x - g i (-(x:ℂ))‖ ≤ C*|x|) :
    ‖weight F r - weight G r‖ ≤ C*(2*r) := by
  obtain ⟨_,ha,hb⟩ := hf.bound
  obtain ⟨_,ha',hb'⟩ := hg.bound
  have h₁ := pass_weight ha hr hf.entire hf.continuous hb hf.limit
  have h₂ := pass_weight ha' hr hg.entire hg.continuous hb' hg.limit
  apply le_of_tendsto (h₁.sub h₂).norm
  filter_upwards [he] with i hi
  have ht := edge_bound (hf.entire i) (hg.entire i) hr hc (fun x hx => hi x (hx.trans hrd))
  rw [edge_eq_weight,edge_eq_weight,← mul_sub,norm_mul,norm_real,Real.norm_eq_abs,
    abs_of_pos hr, mul_comm C r, mul_assoc] at ht
  exact (mul_le_mul_iff_right₀ hr).mp ht

private theorem compare_mass (hf : Interior l f F) (hg : Interior l g G)
    (hr : 0 < r) (hrd : r ≤ d)
    (he : ∀ᶠ i in l, ∀ x : ℝ, |x| ≤ d → ‖f i x - g i (-(x:ℂ))‖ ≤ C*|x|)
    (hz : Tendsto (fun i => f i 0) l (𝓝 z)) :
    ‖mass F r + mass G r - (2*π:ℂ)*z‖ ≤ C*(2*r) := by
  obtain ⟨_,ha,hb⟩ := hf.bound
  obtain ⟨_,ha',hb'⟩ := hg.bound
  have h₁ := pass_mass ha hr hf.entire hf.continuous hb hf.limit
  have h₂ := pass_mass ha' hr hg.entire hg.continuous hb' hg.limit
  apply le_of_tendsto ((h₁.add h₂).sub (hz.const_mul _)).norm
  filter_upwards [he] with i hi
  exact mass_bound (hf.entire i) (hg.entire i) hr (fun x hx => hi x (hx.trans hrd))

theorem Interior.identify (hf : Interior l f F) (hg : Interior l g G)
    (h : Track l f g) (hz : Tendsto (fun i => f i 0) l (𝓝 z)) :
    z = F 0 ∧ z = G 0 := by
  obtain ⟨d,C,hd,hc,he⟩ := h
  have ht : Tendsto (fun r : ℝ => C*(2*r)) (𝓝[>] 0) (𝓝 0) := by
    have hu : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using (hu.const_mul 2).const_mul C
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < d :=
    Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd))
  have hw := le_of_tendsto_of_tendsto
    ((weight_limit hf.continuous).sub (weight_limit hg.continuous)).norm ht
    (hr.mono fun _ hv => compare_weight hf hg hv.1 hv.2.le hc he)
  have heq : F 0 = G 0 := mul_left_cancel₀ (by norm_num : (-2:ℂ) ≠ 0)
    (sub_eq_zero.mp (norm_le_zero_iff.mp hw))
  have hm := le_of_tendsto_of_tendsto
    (((mass_limit hf.continuous).add (mass_limit hg.continuous)).sub_const ((2*π:ℂ)*z)).norm ht
    (hr.mono fun _ hv => compare_mass hf hg hv.1 hv.2.le he hz)
  have hz' := sub_eq_zero.mp (norm_le_zero_iff.mp hm)
  rw [← heq,show (π:ℂ)*F 0 + π*F 0 = (2*π:ℂ)*F 0 by ring] at hz'
  have hπ : (2*π:ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')
  exact ⟨(mul_left_cancel₀ hπ hz').symm,(mul_left_cancel₀ hπ hz').symm.trans heq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc
end
