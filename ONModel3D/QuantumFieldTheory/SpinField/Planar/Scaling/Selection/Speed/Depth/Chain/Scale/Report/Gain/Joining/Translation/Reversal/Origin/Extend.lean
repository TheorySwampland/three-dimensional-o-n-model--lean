module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Associate

/-! Split the passive part of the initial polynomial off the source support. The only gap used here is the lattice spacing between distinct cells. -/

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

variable {V : Finset Site}

open Stress.Fixed.Construction.Mesh.Root (embed)

theorem room (hr : 0 < r) (hu : r/2 ≤ u) (hx : X ⊆ Z) :
    RoomFor r (r/2) (r/2) u X (Z \ X) Z := by
  refine ⟨hx,sdiff_subset,hu,hu,fun x h y hy => ?_⟩
  have hxy : x ≠ y := fun e => (mem_sdiff.mp hy).2 (e ▸ h)
  rw [add_halves,← smul_sub,norm_smul_of_nonneg hr.le]
  exact le_mul_of_one_le_right hr.le (Start.spacing hxy)

theorem splitRoom (hr : 0 < r) (hv : v ≤ r/2)
    (hx : X ⊆ Z) (h : RoomFor r u v u Z Y V) (hd : Disjoint Z Y) :
    RoomFor r (r/2) v (r/2) (Z \ X) Y (V \ X) := by
  refine ⟨sdiff_subset_sdiff h.fst Subset.rfl,fun y hy =>
    mem_sdiff.mpr ⟨h.snd hy,fun hy' => disjoint_left.mp hd (hx hy') hy⟩,
    le_rfl,hv,fun x hx y hy => ?_⟩
  have hxy : x ≠ y := fun e => disjoint_left.mp hd (mem_sdiff.mp hx).1 (e.symm ▸ hy)
  rw [← smul_sub,norm_smul_of_nonneg hr.le]
  exact (add_le_add_right hv (r/2)).trans
    ((add_halves r).le.trans (le_mul_of_one_le_right hr.le (Start.spacing hxy)))

theorem extend_eq (hr : 0 < r) (hu : r/2 ≤ u) (hx : X ⊆ Z) (η : Wide)
    (b : Space F (r/2) r (Z \ X)) (a : Space F (r/2) r X) :
    Append.extend η hr hu hx b a = (room hr hu hx).glue η a b := rfl

set_option maxHeartbeats 1000000 in
theorem split_initial (hr : 0 < r) (hu : r/2 ≤ u) (hv : v ≤ r/2)
    (hx : X ⊆ Z) (h : RoomFor r u v u Z Y V) (hd : Disjoint Z Y)
    (a : Space F (r/2) r X) {b : Space F (r/2) r (V \ X)}
    {c : Space F (r/2) r (Z \ X)} {y : Space F v r Y}
    (he : Same η b ((splitRoom hr hv hx h hd).glue η c y)) :
    Same η (Append.extend η hr hu (hx.trans h.fst) b a)
      (h.glue η (Append.extend η hr hu hx c a) y) := by
  rw [extend_eq,extend_eq]
  exact (glue_right _ _ a he).trans
    (associate _ _ (room hr hu hx) h η a c y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
