module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Exchange.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Select

/-! Physical placement follows the moved root. A nominally
ordinary slot can be substituted on unordered normal readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Exchange

open Network Network.Flow Finset Function
open Recovery.Letter.Restart.Symmetry (Group3 digit point_linear)
open Slot (Mass Room)
open Letter.Period.Magnetic
open Report (zone)
open Packing (Grid)
open Symmetry.Cube (action inside indices site_indices center_digit inside_indices)
open Turn (Same)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v γ t : ℝ} {η : Wide} {m : ℕ}
    (b : Buffer F m u v t) (g : Group3) (i : Grid m) (h : Room F u η γ)

theorem block_matches :
    Matches (b.layout i) (b.layout (digit g.1 m i)) g (indices g m t) := by
  constructor
  · intro j
    change Report.center (Report.site (zone m t) (indices g m t j)) =
      point_linear g.1 (Report.center (Report.site (zone m t) j))
    rw [site_indices,center_digit]
  · intro j
    simp only [Buffer.layout,Buffer.room,site_indices,Equiv.apply_eq_iff_eq]
  intro j
  simp only [Buffer.layout,Buffer.size,site_indices,Equiv.apply_eq_iff_eq]

theorem block {X Y : ↥(zone m t) → Mass F u}
    (he : ∀ j, Same η (X j) (action g (Y (Symmetry.Cube.inside g m t j)))) :
    Same η (b.build i η h.fit.one X)
      (action g (b.build (digit g.1 m i) η h.fit.one Y)) := by
  let f := (zone m t).equivFin.symm
  have hh : Same η (action g (b.build (digit g.1 m i) η h.fit.one Y))
      ((b.layout i).product η h.fit.one h.upper
        (fun j => action g ((Y ∘ f) (indices g m t j)))) :=
    fun _ ht hp => (block_matches b g i).product h ht hp (Y ∘ f)
  refine Same.trans (same_product h (b.layout i) (V := X ∘ f) ?_) hh.symm
  intro j
  rw [comp_apply,comp_apply,show f (indices g m t j) = Symmetry.Cube.inside g m t (f j) from inside_indices g j]
  exact he _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Exchange
end
