module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Gap

/-! For a new label charge only the part of its ball missed by the old cover. An old label at distance d with unit at most d pays for all radii above d. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

variable {z w : Space} {r s d : ℝ}

namespace Gap

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {p : ι → Space} {a : ι → ℝ}
  {q : ι' → Space} {c : ι' → ℝ} {D : ℝ}


open Network.Volume (unitVolume unitVolume_pos)

omit [Fintype ι] in
theorem excess (i : ι) (ha : a i ≤ d) (hz : ‖z‖ = 1)
    (hd : dist z (p i) ≤ d) (hr : 0 < r) (hr' : r ≤ 1) :
    area.real (ball z r \ cover p a r) ≤
      16*unitVolume * min (r^3) (3*d*r^2) := by
  have hv := unitVolume_pos
  have hs : area.real (ball z r \ cover p a r) ≤ 8*unitVolume*r^3 := (measureReal_mono sdiff_subset).trans (ball_area hz hr hr')
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · linarith only [hs,show 0 ≤ unitVolume * r^3 by positivity]
  rcases le_or_gt d r with h|h
  · have hu : ball (p i) r ⊆ cover p a r :=
      fun _ hx => mem_iUnion.mpr ⟨i,ha.trans h,hx⟩
    exact ((measureReal_mono (sdiff_subset_sdiff_right hu)).trans
      (displaced_area hz hd hr hr')).trans_eq (by ring)
  have he := mul_le_mul_of_nonneg_left h.le (by positivity : 0 ≤ unitVolume*r^2)
  linarith only [hs,he,show 0 ≤ unitVolume * r^3 by positivity]

omit [Fintype ι] in
theorem mass_increase (i : ι) (ha : a i ≤ d) (hq : ∀ j, ‖q j‖ = 1)
    (hd : ∀ j, dist (q j) (p i) ≤ d) (c : ι' → ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    mass (Sum.elim p q) (Sum.elim a c) r ≤ mass p a r +
      Fintype.card ι' * (16*unitVolume * min (r^3) (3*d*r^2)) := by
  let E := cover p a r
  have hs : cover (Sum.elim p q) (Sum.elim a c) r ⊆ E ∪ ⋃ j, ball (q j) r \ E := by
    intro x hx
    obtain ⟨j,hj,hh⟩ := mem_iUnion.mp hx
    cases j with
    | inl j => exact Or.inl (mem_iUnion.mpr ⟨j,hj,hh⟩)
    | inr j =>
      by_cases h : x ∈ E
      · exact Or.inl h
      exact Or.inr (mem_iUnion.mpr ⟨j,hh,h⟩)
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  exact (measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum (fun j _ => excess i ha (hq j) (hd j) hr hr')).trans_eq
      (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]))

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
