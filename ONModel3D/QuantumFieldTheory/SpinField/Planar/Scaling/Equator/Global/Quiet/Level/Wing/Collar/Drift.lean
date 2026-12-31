module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Collar.Display
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Approach both curvature parameters by the same small shift.
At Lebesgue points the sum of the bills can be kept arbitrarily
close to its original value while avoiding any countable exception. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar

open Real Filter Set MeasureTheory
open scoped Topology

def Regular (β : ℝ → ℝ) (a : ℝ) :=
  HasDerivAt (fun u => ∫ t in a..u, β t) (β a) a

variable {β : ℝ → ℝ} {a c L w : ℝ} {P : ℝ → Prop}

theorem regular_ae (h : Integrable β) : ∀ᵐ a, Regular β a :=
  (LocallyIntegrable.ae_hasDerivAt_integral h.locallyIntegrable).mono fun a ha => ha a

theorem Regular.mean (h : Regular β a) :
    Tendsto (fun s => s⁻¹*(∫ t in 0..s, β (a+t))) (𝓝[>] 0) (𝓝 (β a)) := by
  have hi := (hasDerivAt_iff_tendsto_slope_zero.mp h).mono_left (nhdsGT_le_nhdsNE 0)
  simpa only [smul_eq_mul,intervalIntegral.integral_same,sub_zero,
    intervalIntegral.integral_comp_add_left,add_zero] using hi

theorem Regular.shifted (ha : Regular β a) (hc : Regular β c)
    (hi : Integrable β) (hp : ∀ᵐ a, P a) (hl : β a+β c < L)
    (C : Set ℝ) (hC : C.Countable) :
    ∃ᶠ d in 𝓝[>] 0, d ∉ C ∧ P (a+d) ∧ P (c+d) ∧ β (a+d) + β (c+d) < L := by
  by_contra hh
  rw [not_frequently] at hh
  obtain ⟨r,hr,hg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  have hu : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 r := Ioo_mem_nhdsGT hr
  obtain ⟨s,hs,ht⟩ := (hu.and
    ((ha.mean.add hc.mean).eventually (gt_mem_nhds hl))).exists
  have he : ∀ᵐ d : ℝ, d ∉ C := by
    rw [ae_iff]
    simpa using hC.measure_zero volume
  have h₁ := measurePreserving_add_left (volume : Measure ℝ) a
  have h₂ := measurePreserving_add_left (volume : Measure ℝ) c
  have h₃ : Integrable (fun d => β (a+d)) := h₁.integrable_comp_of_integrable hi
  have h₄ : Integrable (fun d => β (c+d)) := h₂.integrable_comp_of_integrable hi
  have hm : (fun _ => L) ≤ᵐ[volume.restrict (Icc 0 s)] fun d => β (a+d)+β (c+d) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (Measure.ae_ne volume (0:ℝ)),
      ae_restrict_of_ae he,ae_restrict_of_ae (h₁.quasiMeasurePreserving.ae hp),
      ae_restrict_of_ae (h₂.quasiMeasurePreserving.ae hp)] with d hd hd' hd₁ hd₂ hd₃
    exact le_of_not_gt fun hu => hg (show d ∈ Ioo 0 r from
      ⟨lt_of_le_of_ne hd.1 hd'.symm,hd.2.trans_lt hs.2⟩) ⟨hd₁,hd₂,hd₃,hu⟩
  have hk := intervalIntegral.integral_mono_ae_restrict hs.1.le intervalIntegrable_const
    (h₃.add h₄).intervalIntegrable hm
  simp only [Pi.add_apply] at hk
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    intervalIntegral.integral_add h₃.intervalIntegrable h₄.intervalIntegrable] at hk
  change s⁻¹*(∫ t in 0..s, β (a+t)) + s⁻¹*(∫ t in 0..s, β (c+t)) < L at ht
  rw [← mul_add,inv_mul_lt_iff₀ hs.1] at ht
  exact ht.not_ge hk

theorem Regular.at_depth (ha : Regular β a) (hc : Regular β c)
    (hi : Integrable β) (hp : ∀ᵐ a, P a) (hl : β a+β c < L) (hw : 0 < w)
    (C : Set ℝ) (hC : C.Countable) :
    ∃ᶠ s in 𝓝[>] 0, s ∉ C ∧ P (a+shift w s) ∧ P (c+shift w s) ∧
      β (a+shift w s) + β (c+shift w s) < L := by
  let g := fun d : ℝ => d*w^2/1024
  have hg : Tendsto g (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have ht : Continuous g := by unfold g; fun_prop
      simpa only [g,zero_mul,zero_div] using (ht.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    filter_upwards [self_mem_nhdsWithin] with d hd
    change 0 < d at hd
    change 0 < d*w^2/1024
    positivity
  have he (d : ℝ) : shift w (g d) = d := by
    unfold shift g
    field_simp
  refine frequently_iff.mpr fun {U} hU => ?_
  obtain ⟨d,⟨hd,h₁,h₂,h₃⟩,hu⟩ := ((ha.shifted hc hi hp hl _ (hC.image (shift w))).and_eventually
    (show ∀ᶠ d in 𝓝[>] 0, g d ∈ U from hg hU)).exists
  exact ⟨g d,hu,fun hh => hd ⟨g d,hh,he d⟩,by rw [he]; exact h₁,
    by rw [he]; exact h₂,by rw [he]; exact h₃⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar
end
