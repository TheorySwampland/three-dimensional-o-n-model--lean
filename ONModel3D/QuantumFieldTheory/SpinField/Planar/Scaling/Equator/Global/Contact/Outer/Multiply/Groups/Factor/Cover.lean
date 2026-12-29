module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Reading
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith

/-! A two-window open cover places every sufficiently small compact piece of an
interior footprint in a closed rectangle in one of the windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Critical MeasureTheory Metric Set
open Recovery.Plane.Footprint (J J_le_of_small patchGerm patch_mono)
open Recovery.Plane.Local (rectangle)

private theorem point_rectangle_subset {z : ℂ} {U : Set ℂ} (hz : z ∈ U) :
    rectangle z z ⊆ U := by
  intro w hw
  have he : w = z := Complex.ext (le_antisymm hw.1.2 hw.1.1) (le_antisymm hw.2.2 hw.2.1)
  exact he.symm ▸ hz

/-- Compact interior patches of a footprint are covered by the two rectangle records
whenever the open windows cover the footprint. -/
theorem footprint_le_rectangle_join (μ : FieldLaw 2) {D U V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hcover : D ⊆ U ∪ V) (hne : (U ∪ V).Nonempty) :
    J μ D ≤ rectangleRecord μ U ⊔ rectangleRecord μ V := by
  apply J_le_of_small
  intro W _ hW hWD
  have hopen (E : Set ℂ) (hE : E ∈ ({U,V} : Set (Set ℂ))) : IsOpen E := by
    rcases Set.mem_insert_iff.mp hE with h | h
    · exact h.symm ▸ hU
    · exact (Set.mem_singleton_iff.mp h).symm ▸ hV
  obtain ⟨δ,hδ,hball⟩ := lebesgue_number_lemma_of_metric_sUnion
    (c := ({U,V} : Set (Set ℂ))) hW hopen (by simpa using hWD.trans hcover)
  let r := δ / 3
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r,hr,fun K hK hKW hdiam => ?_⟩
  rcases K.eq_empty_or_nonempty with hn | ⟨z,hz⟩
  · obtain ⟨z,hz | hz⟩ := hne
    · exact (patch_mono (show K ⊆ rectangle z z from hn ▸ empty_subset _)).trans
        ((patch_le_rectangleRecord le_rfl le_rfl (point_rectangle_subset hz)).trans le_sup_left)
    · exact (patch_mono (show K ⊆ rectangle z z from hn ▸ empty_subset _)).trans
        ((patch_le_rectangleRecord le_rfl le_rfl (point_rectangle_subset hz)).trans le_sup_right)
  obtain ⟨E,hE,hzE⟩ := hball z (subset_closure (hKW hz))
  let x : ℂ := ⟨z.re-r,z.im-r⟩
  let y : ℂ := ⟨z.re+r,z.im+r⟩
  have hxy₁ : x.re ≤ y.re := by change z.re-r ≤ z.re+r; linarith
  have hxy₂ : x.im ≤ y.im := by change z.im-r ≤ z.im+r; linarith
  have hRect : rectangle x y ⊆ ball z δ := by
    intro w hw
    change ((z.re-r ≤ w.re ∧ w.re ≤ z.re+r) ∧ (z.im-r ≤ w.im ∧ w.im ≤ z.im+r)) at hw
    rw [mem_ball,dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im (w-z)).trans_lt ?_
    rw [Complex.sub_re,Complex.sub_im]
    have h₁ : |w.re-z.re| ≤ r := abs_le.mpr ⟨by linarith [hw.1.1],by linarith [hw.1.2]⟩
    have h₂ : |w.im-z.im| ≤ r := abs_le.mpr ⟨by linarith [hw.2.1],by linarith [hw.2.2]⟩
    dsimp [r] at h₁ h₂
    linarith
  have hKR : K ⊆ rectangle x y := by
    intro w hw
    change ((z.re-r ≤ w.re ∧ w.re ≤ z.re+r) ∧ (z.im-r ≤ w.im ∧ w.im ≤ z.im+r))
    have hwd := (dist_le_diam_of_mem hK.isBounded hw hz).trans hdiam.le
    rw [dist_eq_norm] at hwd
    have h₁ : |w.re-z.re| ≤ r := (Complex.abs_re_le_norm (w-z)).trans hwd
    have h₂ : |w.im-z.im| ≤ r := (Complex.abs_im_le_norm (w-z)).trans hwd
    exact ⟨⟨by linarith [(abs_le.mp h₁).1],by linarith [(abs_le.mp h₁).2]⟩,
      ⟨by linarith [(abs_le.mp h₂).1],by linarith [(abs_le.mp h₂).2]⟩⟩
  have hRE := hRect.trans hzE
  rcases Set.mem_insert_iff.mp hE with h | h
  · exact (patch_mono hKR).trans
      ((patch_le_rectangleRecord hxy₁ hxy₂ (h ▸ hRE)).trans le_sup_left)
  · exact (patch_mono hKR).trans
      ((patch_le_rectangleRecord hxy₁ hxy₂ ((Set.mem_singleton_iff.mp h) ▸ hRE)).trans le_sup_right)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
