module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Coupling.Tilt
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Variation
import Mathlib.Tactic.Linarith

/-! A perturbation on the joint block tests the discrepancy with the
conditional mark. Its partition function is unchanged by the transfer. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Coupling

open MeasureTheory Finset
open Scaling.Equator.Window.Ramp.Dual

variable {ι Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {R : Agreement ι Ω} {P : Measure Ω} {A B : Finset ι}


namespace Refresh

variable (w : Refresh R P B X) {Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [DecidableEq ι] {C : Finset ι} {u v : Test Ω}
    {F Z : Ω → ℝ} {t : ℝ}

private theorem perturb (hu : Uses R (A ∪ B) u.f) (hf : Uses R B F)
    (hz : Uses R C Z) (ha : A ⊆ C) (hm : Measurable F) (hb : ∀ p, |F p| ≤ 1)
    (hn : Measurable Z) (hc : ∀ p, |Z p| ≤ 1) (t : ℝ) :
    Uses R (C ∪ B) (shift u hm hb hn hc t).f := by
  intro x y he
  have he' j hj := he j (mem_union_left B hj)
  simp only [shift,(hu.mono (union_subset_union ha (Subset.refl _))) x y he,hz x y he',
    (hf.mono (subset_union_right (s₁ := C))) x y he]

theorem deviation (hp : Bounded R P Q) (hu : Uses R (A ∪ B) u.f)
    (hf : Uses R B F) (hz : Uses R C Z) (ha : A ⊆ C) (hi : Disjoint C B)
    (hm : Measurable F) (hb : ∀ p, |F p| ≤ 1)
    (hn : Measurable Z) (hc : ∀ p, |Z p| ≤ 1) (ht : |t| ≤ 1) :
    u.value P Q - cost R P Q A + cost R P Q C +
      t * ((∫ x, Z x * F x ∂Q) - ∫ x, Z x * w.predict u F x ∂Q) - t^2 ≤ cost R P Q (C ∪ B) := by
  have hu' := perturb hu hf hz ha hm hb hn hc t
  let r := shift u hm hb hn hc t
  have hg : Uses R C (w.averaged r).f := w.uses hu'
  have hz' : Stress.Fixed.Gap.Report.Test Z 1 := ⟨hn,hc⟩
  have hf' : Integrable (fun x => Z x * F x) Q :=
    (hz'.mul (show Stress.Fixed.Gap.Report.Test F 1 from ⟨hm,hb⟩)).integrable Q
  have hq : Stress.Fixed.Gap.Report.Test (w.predict u F) 1 :=
    ⟨w.measurable_predict _ hm,w.predict_bound _ hm hb⟩
  have hq' := (hz'.mul hq).integrable Q
  have hl := integral_mono (μ := Q) ((w.averaged r).integrable Q)
    (((w.averaged u).integrable Q).add ((integrable_const (t^2)).add (hq'.const_mul t)))
    (w.shift_le u hm hb hn hc hz hi ht)
  simp only [Pi.add_apply] at hl
  rw [integral_add (g := fun x => t^2 + t * (Z x * w.predict u F x)) ((w.averaged u).integrable Q) ((integrable_const _).add (hq'.const_mul t)),
    integral_add (integrable_const (t^2)) (hq'.const_mul t), integral_const_mul,
    integral_const,probReal_univ,one_smul] at hl
  have h₀ := hp.le_cost (u := w.averaged u) (w.uses hu)
  rw [Test.value,w.preserve] at h₀
  suffices cost R P Q C ≤ cost R P Q (C ∪ B) -
      (u.value P Q - cost R P Q A + t * ((∫ x, Z x * F x ∂Q) -
        ∫ x, Z x * w.predict u F x ∂Q) - t^2) by linarith only [this]
  apply cost_le
  intro v hv
  have hu'' : Uses R (C ∪ B) (w.transfer r v).f := by
    intro x y he
    change v.f x + r.f x - (w.averaged r).f x = v.f y + r.f y - (w.averaged r).f y
    rw [(hv.mono subset_union_left) x y he,show r.f x = r.f y from hu' x y he,
      (hg.mono subset_union_left) x y he]
  have hx := hp.le_cost (u := w.transfer r v) hu''
  rw [Test.value,w.normalize hu' hv (Subset.refl C) hi] at hx
  change (∫ x, v.f x + r.f x - (w.averaged r).f x ∂Q) - _ ≤ _ at hx
  rw [integral_sub (f := fun x => v.f x + r.f x) ((v.integrable Q).add (r.integrable Q)) ((w.averaged r).integrable Q),
    integral_add (v.integrable Q) (r.integrable Q)] at hx
  have hr : (∫ x, r.f x ∂Q) = (∫ x, u.f x ∂Q) + t * ∫ x, Z x * F x ∂Q := by
    change (∫ x, u.f x + t * (Z x * F x) ∂Q) = _
    rw [integral_add (u.integrable Q) (hf'.const_mul t),integral_const_mul]
  unfold Test.value
  linarith only [hx,hr,h₀,hl]

end Refresh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Coupling
end
