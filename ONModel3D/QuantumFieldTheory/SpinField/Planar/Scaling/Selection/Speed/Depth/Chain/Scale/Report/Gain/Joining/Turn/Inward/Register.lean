module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed.Raw

/-! Rotate a valid marked position together with the diagram. A
fresh site is retained precisely when its image is retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward

open Finset
open scoped Classical

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open QFTInfra.Foundation (Point)
open Network.Volume (Space)
open Recovery.Letter.Restart.Symmetry (Group3 Signed site point_linear point_linear_apply)
open Calibration.Symmetry
open Acceleration.Support (Fiber)
open Acceleration.Start.Local (region region_measurable)
open Stress.Fixed.Construction.Mesh.Root (nearest)
open scoped Classical

variable {κ : Type} {F : Frame κ} {X Y : Finset Site} {g : Group3}
    {u r U T b : ℝ} {η θ : Wide}

open Acceleration.Start (Token tag chart)
open Precision.Seed (valid)
open Precision.Seed.Bare (track)
open Recovery.Letter.Restart.Symmetry (embed_site)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Turn.Seed (Match RowTest tracked)
open Acceleration.Support (Carrier)

variable {x : Token F u r X} {y : Token F u r Y}
    (e : X.image (site g.1) = Y) (h : Match g x y)

theorem carrier (g : Group3) {w : Flow.Family} (hw : Carrier F u r X w) :
    Carrier F u r (X.image (site g.1)) (Cube.family g w) := by
  refine ⟨Cube.legal g hw.1,Cube.tuned g hw.2.1,fun i => ?_⟩
  obtain ⟨v,hv,hh⟩ := hw.2.2 i
  refine ⟨site g.1 v,mem_image_of_mem _ hv,?_⟩
  change ‖(Cube.item g (w.2 i)).center - r • embed (site g.1 v)‖ +
    F.protect * (Cube.item g (w.2 i)).last F.ratio.val < u
  rw [Cube.center_item,Cube.last,embed_site,← point_linear_apply,← map_smul,
    ← map_sub,LinearIsometryEquiv.norm_map]
  exact hh

theorem inverse_set (e : X.image (site g.1) = Y) :
    Y.image (site (g⁻¹).1) = X := by
  rw [← e,image_image]
  simp [Function.comp_def]

theorem inverse_match (h : Match g x y) : Match g⁻¹ y x := by
  refine ⟨inverse_set h.1,?_⟩
  rw [← h.2,image_image]
  simp [Function.comp_def,Cube.item_mul,Cube.item_one]

include e h in
theorem rotate {p : Site × Fiber F u r X} (hp : p.2 ∈ valid (track (tag x) p).1) :
    ∃ q : Site × Fiber F u r Y, q.2 ∈ valid (track (tag y) q).1 ∧
      site g.1 p.1 = q.1 ∧ (nodes p.2.val).image (Cube.item g) = nodes q.2.val := by
  let q : Site × Fiber F u r Y := (site g.1 p.1,⟨Cube.family g p.2.val,by
    rw [← e]
    exact carrier g p.2.property⟩)
  refine ⟨q,?_,rfl,(Cube.nodes ..).symm⟩
  have he := tracked e h (p := p) (q := q) rfl
  rw [← he]
  refine ⟨?_,carrier g hp.2⟩
  exact (image_mono (site g.1) hp.1).trans (by rw [e])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward
end
