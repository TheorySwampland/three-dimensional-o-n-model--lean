module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Collar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A positive parameter gap leaves a common spatial margin in all
six regions, including the unbounded exterior of the two inner windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact

open Set Metric UniqueCFT.Entropy.Sweep
open Scaling.Equator.Loop.Time.Lower.Contact (squareUnion_open)

private theorem collar_outer_buffer (S : Finset ℂ) {r s t d : ℝ}
    (hd : d ≤ (t-s)/4*r) :
    thickening d (collarOuter S r s) ⊆ collarOuter S r t := by
  apply (thickening_subset_of_subset d subset_closure).trans
  apply thickening_squareUnion_closure
  convert hd using 1
  ring

private theorem collar_inner_buffer (S : Finset ℂ) {r s t d : ℝ}
    (hd : d ≤ (t-s)/4*r) :
    thickening d (collarInner S r t) ⊆ collarInner S r s := by
  refine (thickening_squareUnion_closure S ?_).trans subset_closure
  convert hd using 1
  ring

private theorem thickening_difference {U U' V V' : Set ℂ} {d : ℝ}
    (hU : thickening d U ⊆ U') (hV : thickening d V' ⊆ V) :
    thickening d (U \ V) ⊆ U' \ V' := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
  refine ⟨hU (mem_thickening_iff.mpr ⟨y,hy.1,hxy⟩),fun hxV => hy.2 ?_⟩
  exact hV (mem_thickening_iff.mpr ⟨x,hxV,by simpa only [dist_comm y x] using hxy⟩)

private theorem thickening_complement {V V' : Set ℂ} {d : ℝ}
    (hV : thickening d V' ⊆ V) :
    thickening d Vᶜ ⊆ (V')ᶜ := by
  intro x hx hxV
  obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
  exact hy (hV (mem_thickening_iff.mpr ⟨x,hxV,by simpa only [dist_comm y x] using hxy⟩))

theorem collarOuter_isOpen (S : Finset ℂ) (r t : ℝ) : IsOpen (collarOuter S r t) :=
  squareUnion_open _ _

theorem collarRing_isOpen (S : Finset ℂ) (r t : ℝ) :
    IsOpen (collarOuter S r t \ collarInner S r t) :=
  (collarOuter_isOpen S r t).sdiff isClosed_closure

theorem collarRing_window (S : Finset ℂ) (r t : ℝ) :
    Window (collarOuter S r t \ collarInner S r t) :=
  (collarOuter_window S r t).sdiff (collarInner_window S r t)

theorem collarExterior_isOpen (S T : Finset ℂ) (r q t : ℝ) :
    IsOpen (collarInner S r t ∪ collarInner T q t)ᶜ :=
  (isClosed_closure.union isClosed_closure).isOpen_compl

/-- One positive spatial buffer works between two parameters in each
of the six records. -/
theorem collar_regions_separated (S T : Finset ℂ) {r q s t : ℝ}
    (hr : 0 < r) (hq : 0 < q) (hst : s < t) :
    ∃ d > 0,
      thickening d (collarOuter S r s) ⊆ collarOuter S r t ∧
      thickening d (collarOuter T q s) ⊆ collarOuter T q t ∧
      thickening d (collarOuter S r s \ collarInner S r s) ⊆
        collarOuter S r t \ collarInner S r t ∧
      thickening d (collarOuter T q s \ collarInner T q s) ⊆
        collarOuter T q t \ collarInner T q t ∧
      thickening d ((collarOuter S r s \ collarInner S r s) ∪
        (collarOuter T q s \ collarInner T q s)) ⊆
        (collarOuter S r t \ collarInner S r t) ∪ (collarOuter T q t \ collarInner T q t) ∧
      thickening d (collarInner S r s ∪ collarInner T q s)ᶜ ⊆
        (collarInner S r t ∪ collarInner T q t)ᶜ := by
  let e := (t-s)/4
  have he : 0 < e := div_pos (sub_pos.mpr hst) (by positivity)
  let d := e*min r q
  have hd : 0 < d := mul_pos he (lt_min hr hq)
  have hdS : d ≤ e*r := mul_le_mul_of_nonneg_left (min_le_left _ _) he.le
  have hdT : d ≤ e*q := mul_le_mul_of_nonneg_left (min_le_right _ _) he.le
  have hSo := collar_outer_buffer S (r := r) (s := s) (t := t) hdS
  have hTo := collar_outer_buffer T (r := q) (s := s) (t := t) hdT
  have hSi := collar_inner_buffer S (r := r) (s := s) (t := t) hdS
  have hTi := collar_inner_buffer T (r := q) (s := s) (t := t) hdT
  have hS := thickening_difference hSo hSi
  have hT := thickening_difference hTo hTi
  refine ⟨d,hd,hSo,hTo,hS,hT,?_,thickening_complement ?_⟩
  · rw [thickening_union]
    exact union_subset_union hS hT
  rw [thickening_union]
  exact union_subset_union hSi hTi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact
end
