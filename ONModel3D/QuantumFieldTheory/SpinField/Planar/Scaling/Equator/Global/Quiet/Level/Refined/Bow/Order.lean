module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Arc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The overlap of the two half sweeps adds only points common
to the two end disks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow

open Real Set

variable {z : ℝ × ℝ} {d s t b : ℝ} {y : ℂ}

theorem represent (z : ℝ × ℝ) (d b : ℝ) (y : ℂ) :
    ∃ a v c : ℝ, ∀ u : ℝ, y ∈ cap z d (b+u) ↔ c < wave a v u := by
  let w := Level.orbit z • y
  refine ⟨4*sin d*(cos b*w.re+sin b*w.im),4*sin d*(-sin b*w.re+cos b*w.im),
    cos z.2*(4+‖w‖^2)-(4-‖w‖^2)*cos d,?_⟩
  intro u
  change cos z.2 < Latitude.height d (b+u) w ↔ _
  rw [Latitude.height,lt_div_iff₀ (by positivity),wave,cos_add,sin_add,sub_lt_iff_lt_add]
  constructor <;> intro hh <;> linarith only [hh]

theorem overlaps (hb : s ≤ b) (ht : b ≤ t) (hm : b-s = t-b) (hu : t-b ∈ Ioc 0 π) :
    upper z d s b ∩ upper z d b t = join z d s b ∩ join z d b t := by
  ext y
  obtain ⟨a,v,c,h⟩ := represent z d b y
  have hs := h (-(t-b))
  have he := h (t-b)
  have hc := h 0
  rw [show b+ -(t-b) = s by linarith only [hm]] at hs
  rw [show b+(t-b) = t by ring] at he
  simp only [wave,cos_zero,sin_zero,add_zero,mul_zero,mul_one] at hc
  constructor
  · rintro ⟨⟨i,hi,h₁⟩,⟨j,hj,h₂⟩⟩
    have hh := upper_extreme hu (v := b-i) (t := j-b) (a := a) (b := v) (c := c)
      ⟨sub_nonneg.mpr hi.2,by linarith only [hm,hi.1]⟩
      ⟨sub_nonneg.mpr hj.1,by linarith only [hj.2]⟩
      ((h _).mp (by rw [show b+ -(b-i) = i by ring]; exact h₁))
      ((h _).mp (by rw [show b+(j-b) = j by ring]; exact h₂))
    rcases hh with hh|⟨hh,hk⟩
    · exact ⟨.inr (hc.mpr hh),.inl (hc.mpr hh)⟩
    exact ⟨.inl (hs.mpr hh),.inr (he.mpr hk)⟩
  intro hy
  exact ⟨hy.1.elim (fun h => ⟨s,left_mem_Icc.mpr hb,h⟩) (fun h => ⟨b,right_mem_Icc.mpr hb,h⟩),
    hy.2.elim (fun h => ⟨b,left_mem_Icc.mpr ht,h⟩) (fun h => ⟨t,right_mem_Icc.mpr ht,h⟩)⟩

theorem inside (hb : s ≤ b) (ht : b ≤ t) (hm : b-s = t-b) (hu : t-b ∈ Ioc 0 π) :
    lower z d s b ∪ lower z d b t = cap z d b ∩ join z d s t := by
  ext y
  constructor
  · rintro (h|h)
    · exact ⟨h _ (right_mem_Icc.mpr hb),.inl (h _ (left_mem_Icc.mpr hb))⟩
    exact ⟨h _ (left_mem_Icc.mpr ht),.inr (h _ (right_mem_Icc.mpr ht))⟩
  intro hy
  by_contra hn
  have h₁ : ¬∀ i ∈ Icc s b, y ∈ cap z d i := fun h => hn (.inl h)
  have h₂ : ¬∀ i ∈ Icc b t, y ∈ cap z d i := fun h => hn (.inr h)
  push Not at h₁ h₂
  obtain ⟨i,hi,hi'⟩ := h₁
  obtain ⟨j,hj,hj'⟩ := h₂
  obtain ⟨a,v,c,h⟩ := represent z d b y
  have hh := lower_extreme hu (v := b-i) (t := j-b) (a := a) (b := v) (c := c)
    ⟨sub_nonneg.mpr hi.2,by linarith only [hm,hi.1]⟩
    ⟨sub_nonneg.mpr hj.1,by linarith only [hj.2]⟩
    (le_of_not_gt fun ht' => hi' (by simpa only [show b+ -(b-i) = i by ring] using (h _).mpr ht'))
    (le_of_not_gt fun ht' => hj' (by simpa only [show b+(j-b) = j by ring] using (h _).mpr ht'))
  have hk : c < a := by
    simpa only [wave,cos_zero,sin_zero,add_zero,mul_zero,mul_one] using
      (h 0).mp (by rw [add_zero]; exact hy.1)
  obtain ⟨hs,he⟩ := hh.resolve_left hk.not_ge
  rcases hy.2 with hs'|he'
  · exact hs.not_gt ((h _).mp (by rw [show b+ -(t-b) = s by linarith only [hm]]; exact hs'))
  exact he.not_gt ((h _).mp (by rw [show b+(t-b) = t by ring]; exact he'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow
end
