module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Word

/-! The same permutation acts on the larger digit cube, its active
zone and the numerical enumeration of that zone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow Finset
open Recovery.Letter.Restart.Symmetry (Group3 digit point_linear point_linear_apply embed_site site)
open Recovery.Layer.Match
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery
open Report (zone)
open Packing (Grid)

variable (g : Group3) (m : ℕ) (r : ℝ)

theorem center_digit (i : Grid m) :
    Report.center (digit g.1 m i) = point_linear g.1 (Report.center i) := by
  rw [Report.center,Report.center,Stair.point,Stair.point,map_smul,point_linear_apply,← embed_site]
  rfl

theorem zone_digit (i : Grid m) : i ∈ zone m r ↔ digit g.1 m i ∈ zone m r := by
  rw [zone,mem_filter,mem_filter,center_digit,LinearIsometryEquiv.norm_map]
  simp

def inside : Equiv.Perm ↥(zone m r) :=
  (digit g.1 m).subtypeEquiv (zone_digit g m r)

def indices : Equiv.Perm (Full.Child m r) :=
  (zone m r).equivFin.symm.trans ((inside g m r).trans (zone m r).equivFin)

theorem site_indices (i : Full.Child m r) :
    Report.site (zone m r) (indices g m r i) = digit g.1 m (Report.site (zone m r) i) := by
  simp only [Report.site,indices,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem position_indices (i : Full.Child m r) :
    Full.position m r (indices g m r i) = site g.1 (Full.position m r i) := by
  rw [Full.position,site_indices]
  rfl

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ}
    {u Δ σ : ℝ} {m : ℕ}
    (S : Report.Step F u Δ σ m A Θ)

theorem matches_layout : Matches (Full.layout S) g (indices g m S.r) := by
  constructor
  · intro i
    change Report.center (Report.site (zone m S.r) (indices g m S.r i)) =
      point_linear g.1 (Report.center (Report.site (zone m S.r) i))
    rw [site_indices,center_digit]
  intro i
  exact (Initial.Step.layout_scale S (Full.row m S.r) _).trans
    (Initial.Step.layout_scale S (Full.row m S.r) i).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
