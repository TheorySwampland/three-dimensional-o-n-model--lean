module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angle.Path

/-! The two half-plane definitions agree on a neighborhood of
each nonzero point of the boundary. The result is even and invariant
under inversion on the punctured plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle

open Complex Filter Set
open scoped Classical Topology

variable {f : ℂ → ℂ} {t : ℂ}

def angular (f : ℂ → ℂ) (t : ℂ) :=
  if 0 ≤ t.re then right f t else right f (-t)

theorem on_right (f : ℂ → ℂ) (ht : 0 ≤ t.re) : angular f t = right f t :=
  ite_eq_left ht

theorem Slice.flip (h : Slice f) (t : ℂ) : angular f (-t) = angular f t := by
  by_cases h₀ : t = 0
  · simp only [h₀,neg_zero]
  rcases lt_trichotomy t.re 0 with ht | ht | ht
  · rw [on_right f (show 0 ≤ (-t).re by rw [neg_re]; exact neg_nonneg.mpr ht.le),
      angular,ite_eq_right ht.not_ge]
  · rw [on_right f (show 0 ≤ (-t).re by simp [ht]),on_right f ht.ge]
    exact (h.seam ht h₀).eq_of_nhds.symm
  rw [on_right f ht.le,angular,ite_eq_right (show ¬0 ≤ (-t).re by
    rw [neg_re]; exact (neg_neg_of_pos ht).not_ge),neg_neg]

theorem Slice.inv_right (h : Slice f) (hr : 0 ≤ t.re) (ht : t ≠ 0) :
    angular f t⁻¹ = angular f t := by
  have hu : 0 ≤ (t⁻¹).re := by
    rw [inv_re]
    exact div_nonneg hr (normSq_nonneg _)
  rw [on_right f hu,on_right f hr,right,right,ratio_inv ht (add_ne hr),
    h.normal_neg (ratio_mem hr ht)]

theorem Slice.invert (h : Slice f) (ht : t ≠ 0) : angular f t⁻¹ = angular f t := by
  rcases le_total 0 t.re with hr | hr
  · exact h.inv_right hr ht
  have hh := h.inv_right (t := -t) (by rw [neg_re]; exact neg_nonneg.mpr hr)
    (neg_ne_zero.mpr ht)
  rwa [inv_neg,h.flip,h.flip] at hh

theorem Slice.holomorphic (h : Slice f) (ht : t ≠ 0) : AnalyticAt ℂ (angular f) t := by
  rcases lt_trichotomy t.re 0 with hr | hr | hr
  · have hu := h.right_analytic (t := -t) (by rw [neg_re]; exact neg_nonneg.mpr hr.le)
      (neg_ne_zero.mpr ht)
    refine (hu.comp (show AnalyticAt ℂ (fun z => -z) t from analyticAt_id.neg)).congr ?_
    filter_upwards [continuous_re.continuousAt.eventually (gt_mem_nhds hr)] with z hz
    exact (ite_eq_right (not_le.mpr hz)).symm
  · refine (h.right_analytic hr.ge ht).congr ?_
    filter_upwards [h.seam hr ht] with z hz
    unfold angular
    split
    · rfl
    exact hz
  refine (h.right_analytic hr.le ht).congr ?_
  filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hr)] with z hz
  exact (on_right f (le_of_lt hz)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle
end
