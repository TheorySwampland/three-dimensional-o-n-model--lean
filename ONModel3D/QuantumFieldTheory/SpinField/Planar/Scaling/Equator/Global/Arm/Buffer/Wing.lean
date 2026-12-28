module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Buffer.Shape

/-! Uniform truncation of the two tips using the same local straight
segments, regardless of the total lengths of the wings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Buffer

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Slot

variable {S : Finset Sweep.Site → ℝ} {r v w l : ℝ}

def west (S : Finset Sweep.Site → ℝ) (r l : ℝ) :=
  price S (Slot.first r l l) (D r ∪ left r (2*l) l) (outer r)

def east (S : Finset Sweep.Site → ℝ) (r l : ℝ) :=
  price S (Slot.last r l l) (D r ∪ right r (2*l) l) (outer r)

theorem first_le (hs : Submodular S) (he : ExteriorMonotone S)
    (hr : 0 < r) (hl : 0 < l) (hv : 2*l ≤ v) (hw : 0 ≤ w) :
    firstCost S r v w l ≤ west S r l := by
  have hvl : l ≤ v := by linarith only [hl,hv]
  rw [west,← first_eq hr hvl]
  refine upper hs he (window_first ..) ((window_D _).union (window_left ..)) (window_outer _)
    ((window_D _).union (window_left ..)) (window_back ..)
    (union_subset_union (Subset.refl _) (inter_subset_inter (front_mono hr hv) (Subset.refl _)))
    (apart_outer fun _ hz => hz.1.1.1) (disjoint_union_right.mpr ⟨?_,?_⟩)
  · refine disjoint_left.mpr fun z hj hx => ?_
    rcases hj with (hd|hy)|hb
    · exact hx.1.2 hd
    · exact hx.2 hy
    exact disjoint_left.mp (apart_wings hr (hl.le.trans hvl) hw) hx.1 hb
  apply apart_outer
  rintro z ((hd|hy)|hb)
  · exact hd.1
  · exact hy.1.1.1
  exact hb.1.1

theorem last_le (hs : Submodular S) (he : ExteriorMonotone S)
    (hr : 0 < r) (hl : 0 < l) (hv : 0 ≤ v) (hw : 2*l ≤ w) :
    lastCost S r v w l ≤ east S r l := by
  have hwl : l ≤ w := by linarith only [hl,hw]
  rw [lastCost,charge_symm,east,← last_eq hr hwl]
  refine upper hs he (window_last ..) ((window_D _).union (window_right ..)) (window_outer _)
    ((window_D _).union (window_right ..)) (window_left ..)
    (union_subset_union (Subset.refl _) (inter_subset_inter (back_mono hr hw) (Subset.refl _)))
    (apart_outer fun _ hz => hz.1.1.1) (disjoint_union_right.mpr ⟨?_,?_⟩)
  · refine disjoint_left.mpr fun z hj hx => ?_
    rcases hj with (hd|hy)|hb
    · exact hx.1.2 hd
    · exact hx.2 hy
    exact disjoint_left.mp (apart_wings hr hv (hl.le.trans hwl)) hb.1 hx.1
  apply apart_outer
  rintro z ((hd|hy)|hb)
  · exact hd.1
  · exact hy.1.1.1
  exact hb.1.1.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Buffer
end
