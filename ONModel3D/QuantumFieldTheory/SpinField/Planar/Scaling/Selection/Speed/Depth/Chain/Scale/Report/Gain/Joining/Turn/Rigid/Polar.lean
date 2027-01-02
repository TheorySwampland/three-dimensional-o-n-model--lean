module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Annuli
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.OriginMap

/-! The point-shell sum over the signed image is an exact reindexing by the true transformed list of point occurrences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Calibration.Symmetry
open Scaling.Selection.Letter.Period.Magnetic
open scoped Classical
variable {κ : Type} {F : Frame κ} (R : Rigid) {w v : Flow.Family} {q : Flow.Sphere}
    {n m k : ℕ} {A B : ℝ}
open Room (tag)
open Scaling.Selection.Letter.Period.Magnetic.Initial
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open Mark.Tree (nodes_join)
open Acceleration.Start.Transfer (shoot)
open Acceleration.Start
open Acceleration.Support (Carrier)
open Shield.Frontier.Letter.Activation.Route.Trace.Component
open Diamond (Gate Ready Natural)
open Network.Flow.Room (MarkAt)
variable {X Y : Finset Site} {u r : ℝ} {T : Tuning κ} {g : Gate F q}
open Transfer (Pair Values openValue)
variable {i j : Pair F} {W V P : Values}
    {d : Transfer.Vector F} {D : Transfer.Dual F}
open Transfer.Bulk (domain display mass ball site_input Size)
open Acceleration.Start.Local (region)
open Network.Volume (Space)
open Recovery.Letter.Restart.Symmetry (site)
open Stress.Fixed.Construction.Mesh.Root (embed)
open MeasureTheory
variable {y y' : Space} {b K : ℝ}
set_option maxHeartbeats 700000
open Room (bottom socket)
open Contact (leg entry)
open Address (report atPoint atMark)
open Network.Flow.Mark.Tree (mem_nodes)
open Acceleration.Support (Fiber slide)
variable {δ : ℝ}
open Room (tag Margins)
open Transfer.Shell (word integrand location density)
variable {ℓ : ℕ} {a : Wide} {i₀ i₁ : Item} {x₀ : Point 2}

variable (h : Room.Ample F T K) (hs : Contact.Setup F T u)
    (hw : Carrier F u r X w) (hv : Carrier F u r Y v)
    (hm : IsPoint w m) (hl : IsPoint v ℓ)
    (L g' : Table.Map ℕ)
    (d : Transfer.Vector F) (D : Transfer.Dual F)
    (a : Wide)
variable {J J' : Site → Values} {x : Fiber F u r X} {y₀ : Fiber F u r Y}
    {g₀ : Group3}

include h hs in
theorem halos_turn (he : (nodes x.val).image (Cube.item g₀) = nodes y₀.val)
    (hW : Covariant (turning g₀) F u r X Y W W)
    (hJ : ∀ i ∈ nodes x.val, Covariant (turning g₀) F u r X Y
      (J (Address.report F u δ r X i)) (J' (Address.report F u δ r Y (Cube.item g₀ i))))
    (hd : Turn.Column.uniform F d) (hD : Fixed F D g₀) :
    halos T W d D L g' a δ x J = polarity g₀.2 x.val * halos T W d D L g' a δ y₀ J' := by
  have hn : (nodes x.val).image (turning g₀).item = nodes y₀.val :=
    by rw [turned_item,he]
  have ht := (turning g₀).points_image hn
  rw [turned_item] at ht
  rw [halos,halos,Occurrence.sum_point hs.fit x.property.1,
    Occurrence.sum_point hs.fit y₀.property.1,← ht,sum_image (Cube.injective g₀).injOn,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hj : Cube.item g₀ i ∈ points y₀.val := ht ▸ mem_image_of_mem _ hi
  have hx := Occurrence.leg (mem_filter.mp hi).1
  have hy := Occurrence.leg (mem_filter.mp hj).1
  rw [atPoint,atPoint,hx,hy]
  exact halo_turn h hs x.property y₀.property (Occurrence.point hi) (Occurrence.point hj)
    L g' d D a hn (by rw [hx,hy,turned_item]) hW (hJ _ (mem_filter.mp hi).1) hd hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
