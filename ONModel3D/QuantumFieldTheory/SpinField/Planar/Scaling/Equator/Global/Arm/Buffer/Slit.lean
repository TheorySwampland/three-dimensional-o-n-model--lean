module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Buffer.Weak

/-! Localize the slit cost to the vertical strip between the
truncation lines. Its price does not involve either wing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Buffer

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Slot

variable {S : Finset Sweep.Site → ℝ} {r v w l e : ℝ}

def cap (r l : ℝ) := strip (2*r) (-(l*r)) (l*r) \ D r

theorem window_cap (r l : ℝ) : Sweep.Window (cap r l) :=
  (window_strip ..).sdiff (window_D _)

def middle (S : Finset Sweep.Site → ℝ) (r l e : ℝ) :=
  price S (seam r e) (keep r e) (cap r l)

theorem middle_le (hs : Submodular S) (he : ExteriorMonotone S)
    (r v w l e : ℝ) : seamCost S r v w l e ≤ middle S r l e := by
  refine upper hs he (window_seam ..) (window_keep ..) (window_cap ..)
    (window_keep ..) ((window_left ..).union (window_right ..)) (Subset.refl _)
    (disjoint_left.mpr fun _ hx hg => hg.2 hx.1) (disjoint_union_left.mpr ⟨?_,?_⟩)
  · refine disjoint_union_right.mpr ⟨disjoint_sdiff_self_right,?_⟩
    have h : keep r e ⊆ D r := union_subset inter_subset_left inter_subset_left
    exact disjoint_left.mpr fun _ hx hg => hg.2 (h hx)
  refine disjoint_union_right.mpr ⟨(seam_disjoint ..).symm,disjoint_left.mpr ?_⟩
  rintro z (hl|hr) hg
  · exact hg.1.2.1.not_ge hl.2
  exact hg.1.2.2.not_ge hr.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Buffer
end
