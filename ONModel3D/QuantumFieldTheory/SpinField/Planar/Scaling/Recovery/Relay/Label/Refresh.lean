module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Coupling.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Variation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! One entropy optimizer controls all bounded tests on the joint record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open Finset MeasureTheory
open Scaling.Thermal.Infrared.Panel.Coupling (Refresh)
open Scaling.Equator.Window.Ramp.Dual

variable {J Ω E : Type} [DecidableEq J] [MeasurableSpace Ω] [MeasurableSpace E]
    {R : Agreement J Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A B C : Finset J} {F : Ω → ℝ} {d : ℝ}

private theorem deviation (w : Refresh R P B E) (hp : Bounded R P Q) (u : Test Ω)
    (hu : Uses R (A ∪ B) u.f) (ha : A ⊆ C) (hi : Disjoint C B)
    (hf : Stress.Fixed.Gap.Report.Test F 1) (hF : Uses R (C ∪ B) F) {t : ℝ} (ht : |t| ≤ 1) :
    u.value P Q - cost R P Q A + cost R P Q C +
      t * ((∫ ω, F ω ∂Q) - ∫ ω, w.predict u F ω ∂Q) - t^2 ≤ cost R P Q (C ∪ B) := by
  let r := Refresh.shift u hf.1 hf.2 (Z := fun _ => 1) measurable_const (by simp) t
  have hr : Uses R (C ∪ B) r.f := by
    intro x y hxy
    change u.f x + t * (1 * F x) = u.f y + t * (1 * F y)
    rw [(hu.mono (union_subset_union ha Subset.rfl)) _ _ hxy,hF _ _ hxy]
  have hg : Uses R C (w.averaged r).f := w.uses hr
  have hiF := hf.integrable Q
  have hpred : Stress.Fixed.Gap.Report.Test (w.predict u F) 1 :=
    ⟨w.measurable_predict u hf.1,w.predict_bound u hf.1 hf.2⟩
  have hip := hpred.integrable Q
  have hshift (x : Ω) :
      (w.averaged r).f x ≤ (w.averaged u).f x + (t^2 + t * w.predict u F x) := by
    simpa only [one_mul] using w.shift_le (A := C) u hf.1 hf.2
      (Z := fun _ => (1:ℝ)) measurable_const (by simp) (fun _ _ _ => rfl) hi ht x
  have hl := integral_mono (μ := Q) ((w.averaged r).integrable Q)
    (((w.averaged u).integrable Q).add ((integrable_const (t^2)).add (hip.const_mul t))) hshift
  simp only [Pi.add_apply] at hl
  rw [integral_add (g := fun x => t^2 + t * w.predict u F x) ((w.averaged u).integrable Q)
    ((integrable_const (t^2)).add (hip.const_mul t)),integral_add (integrable_const (t^2))
    (hip.const_mul t),integral_const_mul,integral_const,probReal_univ,one_smul] at hl
  have h₀ := hp.le_cost (u := w.averaged u) (w.uses hu)
  rw [Test.value,w.preserve] at h₀
  suffices cost R P Q C ≤ cost R P Q (C ∪ B) -
      (u.value P Q - cost R P Q A +
        t * ((∫ ω, F ω ∂Q) - (∫ ω, w.predict u F ω ∂Q)) - t^2) by
    linarith only [this]
  apply cost_le
  intro v hv
  have hv' : Uses R (C ∪ B) (w.transfer r v).f := by
    intro x y hxy
    change v.f x + r.f x - (w.averaged r).f x = v.f y + r.f y - (w.averaged r).f y
    rw [(hv.mono subset_union_left) x y hxy,hr x y hxy,(hg.mono subset_union_left) x y hxy]
  have hc := hp.le_cost (u := w.transfer r v) hv'
  rw [Test.value,w.normalize hr hv (Subset.refl C) hi] at hc
  change (∫ ω, v.f ω + r.f ω - (w.averaged r).f ω ∂Q) - _ ≤ _ at hc
  rw [integral_sub (f := fun ω => v.f ω + r.f ω) ((v.integrable Q).add (r.integrable Q))
    ((w.averaged r).integrable Q),integral_add (v.integrable Q) (r.integrable Q)] at hc
  have hX : (∫ ω, r.f ω ∂Q) = (∫ ω, u.f ω ∂Q) + t * ∫ ω, F ω ∂Q := by
    change (∫ ω, u.f ω + t*(1*F ω) ∂Q) = _
    simp only [one_mul]
    rw [integral_add (u.integrable Q) (hiF.const_mul t),integral_const_mul]
  unfold Test.value
  linarith only [hc,hX,h₀,hl]

theorem refresh_uniform (w : Refresh R P B E) (hp : Bounded R P Q)
    (ha : A ⊆ C) (hi : Disjoint C B) (hd : 0 < d) (hd' : d ≤ 1)
    (hg : cost R P Q (C ∪ B) + cost R P Q A - cost R P Q C -
      cost R P Q (A ∪ B) ≤ d^2/8) :
    ∃ u : Test Ω, Uses R (A ∪ B) u.f ∧ ∀ F : Ω → ℝ, Stress.Fixed.Gap.Report.Test F 1 →
      Uses R (C ∪ B) F →
      |(∫ ω, F ω ∂Q) - ∫ ω, w.predict u F ω ∂Q| ≤ d := by
  obtain ⟨_,hmem,hu⟩ := exists_lt_of_lt_csSup (values_nonempty R P Q (A ∪ B))
    (show cost R P Q (A ∪ B) - d^2/16 < cost R P Q (A ∪ B) from
      sub_lt_self _ (by positivity))
  obtain ⟨u,hU,rfl⟩ := hmem
  refine ⟨u,hU,fun F hf hF => ?_⟩
  have ht : |d/4| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; linarith
  have h₁ := deviation w hp u hU ha hi hf hF ht
  have h₂ := deviation w hp u hU ha hi hf hF (by simpa only [abs_neg] using ht : |-(d/4)| ≤ 1)
  generalize (∫ ω, F ω ∂Q) - (∫ ω, w.predict u F ω ∂Q) = a at h₁ h₂ ⊢
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ hd
    linear_combination 4 * h₂ + 4 * hu.le + 4 * hg
  · apply le_of_mul_le_mul_left _ hd
    linear_combination 4 * h₁ + 4 * hu.le + 4 * hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end
