module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Ordinary.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Narrow.Delay

/-! For a free parent the true occupied radius is r times u. This leaves the full unperturbed child table available beside every active neighbor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Ordinary

open Network Network.Flow Finset Acceleration Calibration
open Letter.Period.Magnetic
open Slot (Room Mass Local point)
open Support (Space Fiber Layout)
open Initial (Tested)
open Cluster (Scheme)
open Parent (Length Entries)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Classical

variable {κ : Type} {F : Frame κ} {η : Wide} {u r H δ γ t : ℝ} {m n : ℕ}
    (g : Scheme F u r H δ m n) (l : Length F u r δ) (h : Room F u η γ) (z : Site)

local notation "v" => r*(1/2+δ)
set_option maxHeartbeats 1200000

open Symmetry.Cube (Cover probe delayed)
open Initial.Place (Invariant act)
open Mark.Tree (nodes nodes_join nodes_scale)

variable (o : F.Tables) {O : Family} (hO : Symmetry.Cube.Cover F (r*u) O)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

def cell (l : Length F u r δ) : Parent.Zoom F u (r*u) where
  factor := l.down.factor
  period := l.down.period
  inside := (congrArg (· * u) l.spacing.symm).le

include hO in
theorem outside : Symmetry.Cube.Cover F u (delayed F (l.index+1) O) := by
  let q : Sphere := (0,Slot.scale F (l.index+1))
  have he : (Mark.undo q).2.val = F.period^(-(-((F.long*(l.index+1):ℕ):ℤ))) := by
    rw [zpow_neg,← Slot.scale_lattice]
    rfl
  refine ⟨⟨Placement.legal_place _ _ hO.valid.1,Placement.tuned_place _ _ he hO.valid.2⟩,
    fun i => (hO.away i).move (q := q) ?_⟩
  change ‖(0:QFTInfra.Foundation.Point 2)‖ + (Slot.scale F (l.index+1)).val*u ≤ _
  rw [norm_zero,zero_add,← l.spacing]

include hO hi in
theorem delay :
    Gap.Fan.outer h o (l.index+1) O = probe h o (delayed F (l.index+1) O) := by
  have ht : Tested (probe h o (delayed F (l.index+1) O)) := ⟨_,fun _ => rfl⟩
  apply ContinuousLinearMap.ext
  refine congrFun ((Gap.Fan.outer_tested h o _ O).ext_point η ht fun w => ?_)
  rw [Gap.Fan.outer,ContinuousLinearMap.comp_apply,Initial.Window.shrink_point,probe,
    Slot.pairing_point,Slot.pairing_point,F.put_slice]
  have hd := outside l hO
  refine (hi (0,Slot.scale F (l.index+1)) _ _ (hd.join h.fit.one w)
    (hO.join h.fit.one ((cell l).atom w)) ?_).symm
  have he : act (0,Slot.scale F (l.index+1)) = Item.scale (Slot.scale F (l.index+1)) := by
    funext x
    rw [act]
    cases x <;> simp [Placement.shift,Item.scale]
  rw [nodes_join,image_union,delayed,Initial.Place.restore,nodes_join,Parent.Zoom.atom,
    nodes_scale,he]
  rfl

theorem view_included (x : Space F (r*u) r {z}) :
    Parent.view h o ((Raise.narrow g).trans g.room) z O r x =
    Parent.view h o g.room z O r (includeSite g z x) := by
  unfold Parent.view includeSite
  simp only [ContinuousLinearMap.comp_apply,Bundle.extend,Start.includeCell]
  rw [N.reindex_comp]
  rfl

include hO hi in
theorem plate_read (x : Mass F u) :
    Parent.view h o ((Raise.narrow g).trans g.room) z O r (plate g l z η x) =
    probe h o (delayed F (l.index+1) O) x := by
  rw [view_included g h z o,include_plate g l h z,Parent.view_place,
    Parent.shrink,← delay l h o hO hi]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Ordinary
end
