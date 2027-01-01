module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Physical.Block

/-! Transport the finite array in the enumeration of its full
physical support. Every slot is compared in the exterior quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow Finset Function
open Recovery.Letter.Restart.Symmetry (Group3 digit point_linear)
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Invariant)
open Gap.Physical (Block)
open Report (zone)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ t : ℝ} {η : Wide} {m : ℕ}
    (b : Block F m u t) (g : Group3)
    {h : Room F u η γ} {o : F.Tables}
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

theorem block_matches : Matches b.layout g (indices g m t) := by
  constructor
  · intro i
    change Report.center (Report.site (zone m t) (indices g m t i)) =
      point_linear g.1 (Report.center (Report.site (zone m t) i))
    rw [site_indices,center_digit]
  exact fun _ => rfl

theorem inside_indices (i : Fin (zone m t).card) :
    (zone m t).equivFin.symm (indices g m t i) = inside g m t ((zone m t).equivFin.symm i) :=
  (zone m t).equivFin.symm_apply_apply _

include hi in
theorem block {X Y : ↥(zone m t) → Mass F u}
    (he : ∀ i, Same h o (X i) (action g (Y (inside g m t i)))) :
    Same h o (b.build η h.fit.one X) (action g (b.build η h.fit.one Y)) := by
  let f := (zone m t).equivFin.symm
  have hh := (block_matches b g).same (h := h) hi (Y ∘ f)
  refine Same.trans (same_product hi b.layout (V := X ∘ f) ?_) hh.symm
  intro i
  rw [comp_apply,comp_apply,show f (indices g m t i) = inside g m t (f i) from inside_indices g i]
  exact he _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
