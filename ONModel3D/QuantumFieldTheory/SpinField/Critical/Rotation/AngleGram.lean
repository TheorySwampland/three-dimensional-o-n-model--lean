module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Dilation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The interval form of the real angular Gram argument. For a
continuous Hankel curve the pairs consisting of its primitive at b
and its increment at b are symmetric. No derivative of the Gram
kernel is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open Set MeasureTheory intervalIntegral
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure AngleGram (r : ℝ) (V : ℝ → H) : Prop where
  pos : 0 < r
  continuous : ContinuousOn V (Ioo (-r) r)
  hankel : ∀ a ∈ Ioo (-r) r, ∀ b ∈ Ioo (-r) r, ∀ c ∈ Ioo (-r) r, ∀ d ∈ Ioo (-r) r,
    a+b = c+d → ⟪V a,V b⟫_ℂ = ⟪V c,V d⟫_ℂ

namespace AngleGram

variable {r a b : ℝ} {V : ℝ → H} (h : AngleGram r V)
include h

theorem zero : (0:ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr h.pos,h.pos⟩

theorem integrable (hb : b ∈ Ioo (-r) r) : IntervalIntegrable V volume 0 b :=
  (h.continuous.mono (ordConnected_Ioo.uIcc_subset h.zero hb)).intervalIntegrable

omit h in
def kernel (V : ℝ → H) (s : ℝ) := ⟪V (s/2),V (s/2)⟫_ℂ

theorem inner_eq (ha : a ∈ Ioo (-r) r) (hb : b ∈ Ioo (-r) r) :
    ⟪V a,V b⟫_ℂ = kernel V (a+b) := by
  have hm : (a+b)/2 ∈ Ioo (-r) r := ⟨by linarith [ha.1,hb.1],by linarith [ha.2,hb.2]⟩
  exact h.hankel _ ha _ hb _ hm _ hm (by ring)

private theorem kernel_integrable (ha : a ∈ Ioo (-r) r) (hb : b ∈ Ioo (-r) r) :
    IntervalIntegrable (kernel V) volume a (a+b) := by
  have hu : uIcc a (a+b) ⊆ Ioo (-(2*r)) (2*r) :=
    ordConnected_Ioo.uIcc_subset
      ⟨by linarith [ha.1,h.pos],by linarith [ha.2,h.pos]⟩
      ⟨by linarith [ha.1,hb.1],by linarith [ha.2,hb.2]⟩
  have hc : ContinuousOn (fun x => V (x/2)) (uIcc a (a+b)) :=
    h.continuous.comp (continuous_id.div_const 2).continuousOn
      (fun x hx => show x/2 ∈ Ioo (-r) r from
        ⟨by linarith [(hu hx).1],by linarith [(hu hx).2]⟩)
  exact (hc.inner hc).intervalIntegrable

variable [CompleteSpace H]

theorem primitive_right (ha : a ∈ Ioo (-r) r) (hb : b ∈ Ioo (-r) r) :
    ⟪V a,∫ x in (0:ℝ)..b, V x⟫_ℂ = ∫ x in a..a+b, kernel V x := by
  change (innerSL ℂ (V a)) _ = _
  have hs := integral_comp_add_left (a := 0) (b := b) (kernel V) a
  rw [add_zero] at hs
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (h.integrable hb),← hs]
  apply integral_congr
  intro x hx
  exact h.inner_eq ha (ordConnected_Ioo.uIcc_subset h.zero hb hx)

theorem primitive_left (ha : a ∈ Ioo (-r) r) (hb : b ∈ Ioo (-r) r) :
    ⟪∫ x in (0:ℝ)..b, V x,V a⟫_ℂ = ∫ x in a..a+b, kernel V x := by
  rw [← inner_conj_symm,h.primitive_right ha hb]
  change Complex.conjCLE.toContinuousLinearMap _ = _
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (h.kernel_integrable ha hb)]
  apply integral_congr
  intro x _
  exact inner_conj_symm _ _

theorem symmetric (ha : a ∈ Ioo (-r) r) (hb : b ∈ Ioo (-r) r) :
    ⟪V a - V 0,∫ x in (0:ℝ)..b, V x⟫_ℂ = ⟪∫ x in (0:ℝ)..a, V x,V b - V 0⟫_ℂ := by
  rw [inner_sub_left,inner_sub_right,h.primitive_right ha hb,h.primitive_right h.zero hb,
    h.primitive_left hb ha,h.primitive_left h.zero ha,zero_add,zero_add]
  have h₁ := integral_add_adjacent_intervals (by simpa using h.kernel_integrable h.zero ha)
    (h.kernel_integrable ha hb)
  have h₂ := integral_add_adjacent_intervals (by simpa using h.kernel_integrable h.zero hb)
    (h.kernel_integrable hb ha)
  rw [add_comm b a] at h₂ ⊢
  rw [← sub_eq_iff_eq_add'.mpr h₁.symm,← sub_eq_iff_eq_add'.mpr h₂.symm]
  abel

end AngleGram

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
