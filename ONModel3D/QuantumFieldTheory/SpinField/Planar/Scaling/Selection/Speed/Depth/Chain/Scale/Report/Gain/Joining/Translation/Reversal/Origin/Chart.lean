module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Arrangement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Empty

/-! The display used by the original multilinear probe rescales every local placement by a single dilation. It preserves every node of the initial word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Network Network.Flow Acceleration Calibration
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Support (Space Fiber)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed
open Direct.Stack (Same Symmetric)
open Mark.Tree (nodes nodes_join)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v w r : ℝ} {X Y Z : Finset Site} {η : Wide}

open Precision.Circuit.Action (Uses)
open Precision.Circuit
open Scaling.Selection.Letter.Period.Magnetic
open Initial.Place (act)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {a : Space F u r X} {b : Space F v r Y}
    {p q : Site → Space F (r/2) r {0}}
set_option maxHeartbeats 950000

open Joining.Precision
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (empty_join)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed (slot_nodes frameAt act_compose)
open Initial.Place (compose Invariant)
open Joining.Precision.Visit (dilation dilation_mul)

variable {M L ℓ : ℕ} {o : F.Tables}
    {hA : 1 ≤ F.protect} {hs : (Slot.scale F ℓ).val/2 < 1/2}
    {O : ContinuousMultilinearMap ℝ (fun _ : ↥(box M) =>
      Space F ((Slot.scale F ℓ).val/2) (Slot.scale F ℓ).val {0}) ℝ}

local notation "r₀" => Subtype.val (Slot.scale F ℓ)

theorem placed_scale (F : Frame κ) (ℓ L : ℕ) (i : Site) (y : Item) :
    act (0,dilation F ℓ L) (Placement.shift ((Slot.scale F ℓ).val • embed i) y) =
      act ((Recovery.Letter.Bump.mesh L).val • embed i,dilation F ℓ L) y := by
  rw [← Precision.Circuit.Exterior.act_one,act_compose]
  have he : compose (0,dilation F ℓ L) ((Slot.scale F ℓ).val • embed i,⟨1,one_pos⟩) =
      ((Recovery.Letter.Bump.mesh L).val • embed i,dilation F ℓ L) := by
    refine Prod.ext ?_ (Subtype.ext (mul_one _))
    change 0 + (dilation F ℓ L).val • ((Slot.scale F ℓ).val • embed i) = _
    rw [zero_add,smul_smul,dilation_mul]
  rw [he]

theorem chart_nodes (hV : box M ⊆ box L)
    (hd : (Recovery.Letter.Bump.mesh L).val ≤ (Slot.scale F ℓ).val) (hp : ∃ p : ℤ, (Recovery.Letter.Bump.mesh L).val = F.period^p)
    (x : Site → Fiber F ((r₀)/2) (r₀) {0}) :
    ((box M).biUnion (pieces (r₀) x)).image (act (0,dilation F ℓ L)) =
      nodes ((Joining.Precision.Visit.chartLayout ℓ hV hd hp (Joining.Precision.Visit.border hV)).assemble
        (fun i => Support.slot (x ((box M).equivFin.symm i).val))).val := by
  ext w
  rw [mem_image,slot_nodes]
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
    change z ∈ nodes (Placement.translate ((r₀) • embed i) (x i).val) at hz
    rw [Turn.translated] at hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    rw [placed_scale] at he
    refine ⟨(box M).equivFin ⟨i,hi⟩,y,?_,?_⟩
    · rw [Equiv.symm_apply_apply]
      exact hy
    change act ((Recovery.Letter.Bump.mesh L).val • embed ((box M).equivFin.symm ((box M).equivFin ⟨i,hi⟩)).val,
      dilation F ℓ L) y = w
    rw [Equiv.symm_apply_apply]
    exact he
  rintro ⟨j,y,hy,he⟩
  let i := ((box M).equivFin.symm j).val
  refine ⟨Placement.shift ((r₀) • embed i) y,mem_biUnion.mpr
    ⟨i,((box M).equivFin.symm j).property,?_⟩,?_⟩
  · change _ ∈ nodes (Placement.translate ((r₀) • embed i) (x i).val)
    rw [Turn.translated]
    exact mem_image_of_mem _ hy
  rw [placed_scale]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
